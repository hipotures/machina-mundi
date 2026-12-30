import Std

/-! Integer tests of Section 8. Closed intervals are scaled by 10^9.
    All divisions below have the Euclidean convention for positive denominators.
    The verifier fails closed on a malformed interval or a depleted depth budget. -/
namespace BinaryMM.Check

def scale : Int := 1000000000
def kMax : Int := 556000000

structure Box where
  t : Int
  tMax : Int
  p : Int
  pMax : Int
  r : Int
  rMax : Int
deriving Repr, DecidableEq

def start : Box := ⟨222000000, 440000000, 222000000, scale, 222000000, 740000000⟩

def up (a b : Int) : Int := -((-a) / b)
/-- A bounded number of Newton updates suffices for typical discriminants.
    Both inequalities are checked before using the candidate. -/
def newton (n : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k+1, x =>
    let y := (x+n/x)/2
    if y < x then newton n k y else x

def floorRoot (n : Nat) : Nat :=
  let v := newton n 8 (1 <<< (n.log2/2 + 1))
  if v*v ≤ n ∧ n < (v+1)*(v+1) then v else n.sqrt

theorem floorRoot_eq (n : Nat) : floorRoot n = n.sqrt := by
  unfold floorRoot
  dsimp only
  split
  · rename_i h
    apply Nat.le_antisymm
    · apply Nat.le_of_not_gt; intro h'
      exact (Nat.not_le_of_lt (Nat.lt_succ_sqrt n))
        (Nat.le_trans (Nat.mul_self_le_mul_self h') h.1)
    · apply Nat.le_of_not_gt; intro h'
      exact (Nat.not_le_of_lt h.2)
        (Nat.le_trans (Nat.mul_self_le_mul_self h') (Nat.sqrt_le n))
  · rfl

def isqrt (a : Int) : Int := Int.ofNat (floorRoot a.toNat)

def root (a b c : Int) : Int :=
  let disc := b*b - 4*a*c
  if disc < 0 then -1 else (-b + isqrt disc) / (2*a) + 1

def strip (t i j s : Int) : Int × Int :=
  let gap := (if i*i ≤ t*scale then t*scale/i + i else isqrt (4*t*scale)) - j - s
  let rate := i*(t+i) - t*scale
  let lo := if gap > 0 then
    if rate > 0 then min (t*scale/i) (gap*t*scale/rate) else t*scale/i
    else 0
  let hi := if rate < 0 then min i (up (-gap*t*scale) (-rate)) else i
  (lo,hi)

def coupled (y other g gOther l u : Int) : Bool :=
  if y = 0 then true else
  let support := min scale (root 1 (-l-g) (scale*y))
  if support < 0 then false else
  let wOther := min (scale-u) (gOther + up ((l+gOther)^2) (4*scale))
  let den := max (l-other) wOther
  if den ≤ 0 ∨ g+y ≤ 0 then true else
  let slack := l-y-y*scale/(g+y)
  decide ((scale-support)*other ≤ slack*den)

def dualReject (u lam l low high m md g aMax yMax : Int) : Bool :=
  let den := lam+2*(l-kMax)+kMax-scale-low
  if low > 0 ∧ den ≤ 0 then true else
  let nu := if low > 0 then low*scale/den else 0
  let nuHi := scale-u*scale/m
  if nu > nuHi ∨ nu ≥ scale then true else
  let rd := u*scale/(scale-nu)
  let jd := max 0 (rd+scale-2*kMax-high)
  if jd > md then true else
  let gd := kMax-u-rd+up (nuHi*(md-jd)) md
  let c := nu*scale/md
  let yd := max 0 (u-kMax+c*(nu-2*kMax-high)/scale+isqrt (4*c*(scale+c)*u/scale))
  let y := max 0 (scale-aMax-g)
  if gd < 0 ∨ y > yMax ∨ 4*scale*yd > (l+gd)^2 then true else
  !(coupled y yd g gd l u && coupled yd y gd g l u)

def fresh (t rMax m top : Int) : Bool :=
  decide (rMax*(t+rMax) ≤ t*scale ∧ m ≤ 4*t ∧
    (top+scale-t)^2*m*m < 4*t*(m+scale)*(2*m-t)*scale ∧
    top < 2*(t*scale/rMax)+m-up (m*t*scale) (rMax*(t+rMax)))

def reject (box : Box) (low high : Int) : Bool :=
  let t := box.t
  let pMax := box.pMax
  let lam := scale-box.p
  let u := scale-kMax-box.tMax
  let rMax := min box.rMax (kMax+high-t)
  if u ≤ 0 ∨ t ≤ 0 ∨ box.r ≤ 0 then false else
  if rMax < box.r ∨ pMax*rMax < t*scale ∨ kMax+high < 2*u then true else
  let m := kMax+high-u
  let md := kMax+high-t
  if m ≤ 0 ∨ md ≤ 0 then false else
  let j := max 0 (box.r+scale-2*kMax-high)
  if j > m then true else
  let g := kMax-t-box.r+up (lam*(m-j)) m
  if g < 0 then true else
  let l := kMax+box.tMax
  let w := root 1 (scale-g-l) (-g*scale)
  let yMax := min (up (l*w) (scale+w)) (up ((l+g)^2) (4*scale))
  let aMin := max t (max (scale-w) (scale-g-yMax))
  let s := up (pMax+rMax) 2
  let b := pMax+rMax-aMin
  if b < t ∨ s*s < t*scale then true else
  let (x,xHi) := strip t rMax b s
  let (z,zHi) := strip t b rMax s
  if x > xHi ∨ z > zHi ∨ x+z > s then true else
  let a := min scale (s+isqrt (s*s-t*scale)+1)
  let aMax := if rMax*rMax < t*scale then
    let rate := max 0 ((rMax+t)*rMax-t*scale)
    min a (3*s-t*scale/rMax-rMax+up (rate*min rMax (s-z)) (t*scale)) else a
  if aMax < aMin ∨ x > pMax ∨ z > aMax then true else
  if aMax*xHi+pMax*zHi < t*scale then true else
  let cap := fun v => aMax*v+(pMax-v)*(s-v)
  if max (cap x) (cap (s-z)) < t*scale then true else
  fresh t rMax m (kMax+yMax+s) || dualReject u lam l low high m md g aMax yMax

def bounds (b : Box) : Int × Int :=
  let lam := scale-b.p
  let u := scale-kMax-b.tMax
  let low := max 0 (max (b.t+b.r-kMax) (b.t+b.t*scale/b.pMax-kMax))
  let h := root (scale+lam) ((scale+lam)*(kMax-u)-lam*scale) (lam*scale*(2*u-kMax))
  let m := kMax+h
  if h < low ∨ m < 2*u then (low,low-1)
  else if (scale-b.pMax)*m ≥ (m-2*u)*(2*m-3*u)
    then (low,min h (root 2 (2*kMax-3*u-lam) (lam*(2*u-kMax))))
    else (low,h)

def small (b : Box) (lo hi : Int) : Bool :=
  decide (hi-lo ≤ 2*(b.tMax-b.t)+b.pMax-b.p+b.rMax-b.r+1)

def inner (b : Box) : Nat → Int → Int → Bool
  | 0, _, _ => false
  | n+1, lo, hi =>
    if reject b lo hi then true else
    if small b lo hi then false else
    let m := (lo+hi)/2
    inner b n lo m && inner b n m hi

def valid (b : Box) : Bool :=
  decide (start.t ≤ b.t ∧ b.tMax ≤ start.tMax ∧ start.p ≤ b.p ∧
          b.pMax ≤ start.pMax ∧ start.r ≤ b.r ∧ b.rMax ≤ start.rMax)

def leaf (b : Box) : Bool :=
  if !valid b then false else
  let (lo,hi) := bounds b
  if hi < lo then true else inner b 32 lo hi

def score (d w : Int) : Int := if d > 1 then d*w else 0

def split (b : Box) : Box × Box :=
  let dt := score (b.tMax-b.t) 3
  let dp := score (b.pMax-b.p) 1
  let dr := score (b.rMax-b.r) 1
  if dt ≥ dp ∧ dt ≥ dr then
    let m := (b.t+b.tMax)/2
    ({ b with tMax := m }, { b with t := m })
  else if dp ≥ dr then
    let m := (b.p+b.pMax)/2
    ({ b with pMax := m }, { b with p := m })
  else
    let m := (b.r+b.rMax)/2
    ({ b with rMax := m }, { b with r := m })

def check : Nat → Box → Bool
  | 0, _ => false
  | n+1, b => leaf b || (check n (split b).1 && check n (split b).2)


/-- Proofs for small subtrees can be checked in separate modules. Both
    children of a join are fixed by the parent, including the split point. -/
inductive Covered : Box → Prop where
  | verified {b : Box} (fuel : Nat) (ok : check fuel b = true) : Covered b
  | join {b : Box} (left : Covered (split b).1) (right : Covered (split b).2) : Covered b

end BinaryMM.Check
