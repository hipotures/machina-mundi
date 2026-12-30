"""Generate kernel proof obligations. The oracle only chooses the split plan.

Run from the Lean project directory. A wrong split, unchecked leaf or
insufficient recursion depth is a Lean build error. No value specific to a
successful Python comparison is a theorem input.
"""
from pathlib import Path
from dataclasses import dataclass
import runpy

oracle = runpy.run_path(str(Path(__file__).resolve().parents[2] / "certificate-v4.py"))
D, K, root, reject = [oracle[k] for k in ("D","K","root","reject")]

@dataclass
class Node:
    box: tuple
    trials: int
    height: int
    nodes: int
    leaves: int
    children: tuple = ()

def plan(box):
    t,T,p,P,r,R = box
    lam, u = D-p,D-K-T
    low = max(0,t+r-K,t+t*D//P-K)
    H = root(D+lam, (D+lam)*(K-u)-lam*D,lam*D*(2*u-K))
    m = K+H
    if H < low or m < 2*u:
        return Node(box,0,1,1,1)
    if (D-P)*m >= (m-2*u)*(2*m-3*u):
        H = min(H,root(2,2*K-3*u-lam,lam*(2*u-K)))
    if H < low:
        return Node(box,0,1,1,1)
    stack, tests, leaves = [(low,H)],0,0
    while stack:
        l,h = stack.pop()
        tests += 1
        if reject(box,l,h) is not None:
            leaves += 1
        elif h-l <= 2*(T-t)+P-p+R-r+1:
            break
        else:
            mid=(h+l)//2
            stack.extend([(l,mid),(mid,h)])
    else:
        return Node(box,tests,1,1,leaves)
    widths = T-t,P-p,R-r
    assert max(widths)>1
    j=2*max(range(3),key=lambda i:(3,1,1)[i]*widths[i] if widths[i]>1 else 0)
    mid=(box[j]+box[j+1])//2
    a = plan(box[:j+1]+(mid,)+box[j+2:])
    b = plan(box[:j]+(mid,)+box[j+1:])
    return Node(box, tests+a.trials+b.trials, max(a.height,b.height)+1,
                1+a.nodes+b.nodes,a.leaves+b.leaves,(a,b))

def parts(n, limit):
    if n.children and n.trials+n.nodes*2>limit:
        for c in n.children:
            yield from parts(c,limit)
    else:
        yield n

HEADER = """set_option Elab.async false
namespace BinaryMM.Check
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
"""
OUTPUT = Path('BinaryMM/Generated')
BLOCK = 92
GROUP = 72

def literal(node):
    return '⟨'+', '.join(map(str,node.box))+'⟩'

def generate():
    tree = plan(oracle['START'])
    print(f'Outer {tree.nodes}, depth {tree.height}, inner {tree.trials}, exclusions {tree.leaves}')
    assert (tree.nodes,tree.height,tree.trials,tree.leaves)==(64617,31,359237,127317)
    pieces = list(parts(tree,BLOCK))
    OUTPUT.mkdir(exist_ok=True)
    names,imports = {},[]
    for start in range(0,len(pieces),GROUP):
        group = f'Part{start//GROUP:03}'
        imports.append(f'import BinaryMM.Generated.{group}')
        lines = ['import BinaryMM.Check',HEADER]
        for i,node in enumerate(pieces[start:start+GROUP],start):
            name = f'piece{i}'
            names[node.box]=name
            lines.append(f'theorem {name} : Covered {literal(node)} :=\n'
                         f'  .verified {node.height} (by decide +kernel)\n')
        lines.append('end BinaryMM.Check\n')
        (OUTPUT/(group+'.lean')).write_text('\n'.join(lines))
    # Every join has two distinct children computed in Lean from the parent.
    count = 0
    lines = imports+[HEADER]
    def merge(n):
        nonlocal count
        if n.box in names:
            return names[n.box]
        a,b = map(merge,n.children)
        name = f'join{count}'
        count += 1
        lines.append(f'theorem {name} : Covered {literal(n)} := .join {a} {b}')
        return name
    top=merge(tree)
    assert count+1==len(pieces)
    lines += [f'theorem covered : Covered start := {top}', '#print axioms covered', 'end BinaryMM.Check\n']
    (OUTPUT/'Full.lean').write_text('\n'.join(lines))
    print(f'{len(pieces)} subtree obligations, {count} joins, {len(imports)} pieces of build output')
    return len(imports)

if __name__ == '__main__':
    generate()
