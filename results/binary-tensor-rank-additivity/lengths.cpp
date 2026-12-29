// Check the lower bounds by adding one simple tensor at a time.
// Requires the covering proof (burnside.py + distinct.cpp).
#define CHECK_LENGTHS
#include "distinct.cpp"
#include <unordered_map>

using Groups=unordered_map<U,vector<int>>;

bool test_neighbor(U t, int s, const Groups &groups,
                   const vector<array<U,4>> &key, const vector<int> &length) {
    if(!t) return s!=9;
    Graph G(t);
    U label=G.test(0);
    auto it=groups.find(label);
    if(it==groups.end()) return false;
    const auto &candidates=it->second;
    // Refine only when a still possible row has a forbidden length.
    array<U,4> req={label,0,0,0};
    for(int level=0;level<4;level++){
        bool found=false, bad=false;
        for(int i:candidates){
            bool match=true;
            for(int j=1;j<=level;j++) if(req[j]!=key[i][j]) match=false;
            if(!match) continue;
            found=true;
            bad |= s==9 ? (length[i]<8) : (length[i]>s+1);
        }
        if(!found) return false;
        if(!bad) return true;
        if(level==3 || candidates.size()==1) return false;
        req[level+1]=G.test(level+1);
    }
    return false;
}

int main() {
    auto data=load_data();
    const int n=data.size();
    ifstream f("t4f2_decompositions.npy",ios::binary);
    f.seekg(80);
    vector<int> length(n);
    vector<array<U,4>> key(n);
    Groups groups;
    vector<int> sources;
    int counts[10]={};
    for(int i=0;i<n;i++) {
        unsigned char terms[27];
        if(!f.read((char*)terms,27)) throw runtime_error("truncated terms");
        for(int j=0;j<27;j+=3)
            length[i]+=terms[j] && terms[j+1] && terms[j+2];
        if(!length[i]) throw runtime_error("empty sum");
        if(length[i]<=6 || length[i]==9) {
            sources.push_back(i);
            counts[length[i]]++;
        }
    }
    if(f.peek()!=EOF) throw runtime_error("trailing bytes");
    #pragma omp parallel for num_threads(8) schedule(static)
    for(int i=0;i<n;i++) key[i][0]=Graph(data[i]).test(0);
    for(int i=0;i<n;i++) groups[key[i][0]].push_back(i);
    // Compute deeper keys only for rows that tie at the preceding level.
    vector<int> ties;
    for(auto &p:groups) if(p.second.size()>1)
        for(int i:p.second) ties.push_back(i);
    for(int level=1;level<4;level++) {
        #pragma omp parallel for num_threads(8) schedule(dynamic)
        for(int j=0;j<int(ties.size());j++){
            int i=ties[j];
            key[i][level]=Graph(data[i]).test(level);
        }
        sort(ties.begin(),ties.end(),[&](int a,int b){return key[a]<key[b];});
        vector<int> again;
        for(size_t j=0;j<ties.size();j++)
            if((j && key[ties[j]]==key[ties[j-1]]) ||
               (j+1<ties.size() && key[ties[j]]==key[ties[j+1]]))
                again.push_back(ties[j]);
        ties.swap(again);
    }
    if(!ties.empty()) throw runtime_error("incomplete orbit separation");
    vector<U> simple;
    for(int x=1;x<16;x++) for(int y=1;y<16;y++) for(int z=1;z<16;z++) {
        U t=0;
        for(int a=0;a<4;a++) for(int b=0;b<4;b++)
            if((x>>a)&(y>>b)&1) t|=U(z)<<(16*a+4*b);
        simple.push_back(t);
    }
    sort(simple.begin(),simple.end());
    if(simple.size()!=3375 || !simple[0] || adjacent_find(simple.begin(),simple.end())!=simple.end())
        throw runtime_error("simple tensors");
    long long failures=0;
    #pragma omp parallel for num_threads(12) schedule(dynamic) reduction(+:failures)
    for(int j=0;j<int(sources.size());j++) {
        int i=sources[j];
        for(U t:simple)
            failures+=!test_neighbor(data[i]^t,length[i],groups,key,length);
    }
    for(int s=1;s<=9;s++) if(counts[s])
        cout<<"source length "<<s<<" rows "<<counts[s]<<" additions "<<counts[s]*simple.size()<<endl;
    cout<<"total additions "<<sources.size()*simple.size()<<" failures "<<failures<<endl;
    return failures?1:0;
}
