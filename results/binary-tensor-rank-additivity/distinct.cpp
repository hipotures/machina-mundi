// Separating invariants for the supplied binary 4x4x4 representatives.
// No stored rank labels, stabilizers or hashes are read.
// g++ -std=c++17 -O3 -fopenmp distinct.cpp -o distinct
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
#include <stdexcept>
using namespace std;
using U = uint64_t;
using Colors = array<array<U,16>,3>;

// All arithmetic on labels is unsigned modulo 2^64. Only the implication
// "equivalent tensors have equal labels" is needed.
U mix(U a) {
    a ^= a >> 31;
    a *= 0x6eed0e9da4d94a4fULL;
    return a ^ (a >> 25);
}
struct Graph {
    int pairval[3][16][16] = {};
    Colors base = {};
    Graph(U t) {
        for(int i=0;i<4;i++) for(int j=0;j<4;j++) for(int k=0;k<4;k++)
            if((t>>(16*i+4*j+k))&1) {
                pairval[0][1<<i][1<<j] ^= 1<<k;
                pairval[1][1<<j][1<<k] ^= 1<<i;
                pairval[2][1<<k][1<<i] ^= 1<<j;
            }
        for(int a=0;a<3;a++) for(int x=1;x<16;x++) {
            int zeros=1;
            for(int y=1;y<16;y++) {
                auto &M=pairval[a];
                if(x&(x-1)) M[x][y]=M[x&(x-1)][y]^M[x&-x][y];
                else if(y&(y-1)) M[x][y]=M[x][y&(y-1)]^M[x][y&-y];
                zeros += M[x][y]==0;
            }
            // Kernel size is the same in either direction of the slice.
            base[a][x]=mix(zeros);
        }
    }

    Colors step(const Colors &v) const {
        Colors out = {}, sums = {};
        // sums[a][z] = sum of colors of all x with <x,z>=1
        for(int a=0;a<3;a++) for(int z=1;z<16;z++) for(int x=1;x<16;x++)
            if(__builtin_parity(x&z)) sums[a][z]+=v[a][x];
        for(int a=0;a<3;a++) {
            int b=(a+1)%3, c=(a+2)%3;
            for(int x=1;x<16;x++) {
                U lines=0, triples=0;
                for(int y=1;y<16;y++) {
                    lines += v[a][y]*v[a][x^y];
                    triples += v[b][y]*sums[c][pairval[a][x][y]];
                }
                out[a][x]=mix(v[a][x]+mix(lines)+3*mix(triples));
            }
        }
        return out;
    }

    U label(const Colors &v) const {
        U result=0;
        for(int a=0;a<3;a++) {
            U sum=0;
            for(int x=1;x<16;x++) sum+=v[a][x];
            result+=mix(sum);
        }
        return result;
    }

    U test(int level) const {
        auto v=step(base);
        if(!level) return label(v);
        v=step(v);
        U result=0;
        for(int i=0;i<3;i++) for(int x=1;x<16;x++) {
            auto w=v;
            w[i][x]+=123456789;
            if(level==1) result+=mix(label(step(step(w))));
            else for(int j=0;j<3;j++) for(int y=1;y<16;y++) {
                auto u=w;
                u[j][y]+=333333333;
                if(level==2) result+=mix(label(step(step(step(u)))));
                else if (i!=j) for(int z=1;z<16;z++) {
                    auto r=u;
                    r[3-i-j][z]+=555555555;
                    result+=mix(label(step(step(step(r)))));
                }
            }
        }
        return result;
    }
};

vector<U> load_data() {
    constexpr int n=394776;
    vector<U> data(n);
    ifstream f("t4f2_tensors.npy",ios::binary);
    f.seekg(80);
    for(auto &t:data) {
        unsigned char bytes[8];
        if(!f.read((char*)bytes,8)) throw runtime_error("truncated array");
        for(int j=0;j<8;j++) t|=U(bytes[j])<<(8*j);
        if(!t) throw runtime_error("zero tensor");
    }
    if(f.peek()!=EOF) throw runtime_error("trailing bytes");
    return data;
}

#ifndef CHECK_LENGTHS
int main() {
    auto data=load_data();
    const int n=data.size();
    vector<int> todo;
    for(int i=0;i<n;i++) todo.push_back(i);
    vector<array<U,4>> keys(n);
    for(int level=0;level<4 && !todo.empty();level++) {
        #pragma omp parallel for num_threads(6) schedule(static)
        for(int j=0;j<int(todo.size());j++) {
            int i=todo[j];
            keys[i][level]=Graph(data[i]).test(level);
        }
        sort(todo.begin(),todo.end(),[&](int i,int j){return keys[i]<keys[j];});
        vector<int> again;
        for(size_t i=0;i<todo.size();i++) {
            if((i && keys[todo[i]]==keys[todo[i-1]]) ||
               (i+1<todo.size() && keys[todo[i]]==keys[todo[i+1]]))
                again.push_back(todo[i]);
        }
        cout<<"round "<<level<<" tested "<<todo.size()<<" tied rows "<<again.size()<<endl;
        todo.swap(again);
    }
    if(!todo.empty()){
        for(int i=0;i<min(60,int(todo.size()));i++) cout<<todo[i]<<" ";
        cout<<endl;
        return 1;
    }
    cout<<"inequivalent nonzero tensors "<<n<<endl;
}
#endif
