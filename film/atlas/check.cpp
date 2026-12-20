// Read the actual compressed text files, check both Hamiltonian cycles and
// accumulate every edge in a symmetric adjacency image. The indices on disk
// are little endian. Peak allocation is about 324 MiB.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <vector>
#include <zlib.h>
using namespace std;
using U = uint32_t;
const U N=68046004, E=119080180, W=4096, halfN=N/2, H=17011825;
struct Reader {
    gzFile f;
    unsigned char buf[1<<16];
    int i=0, n=0;
    Reader(const char *name) : f(gzopen(name,"rb")) {assert(f);gzbuffer(f,1<<18);}
    int next(){
        if(i==n){i=0;n=gzread(f,buf,sizeof(buf));assert(n>=0);if(!n)return -1;}
        return buf[i++];
    }
    U get(){
        int ch=next(); assert(ch>='0'&&ch<='9'); U result=0;
        do{result=result*10+ch-'0';ch=next();}while(ch>='0'&&ch<='9');
        assert(ch==' '||ch=='\n');return result;
    }
    void end(){assert(next()==-1 && gzeof(f));assert(gzclose(f)==Z_OK);}
};
int main(int argc, char**argv){
    assert(argc==2);
    if(string(argv[1])=="matrix"){
        Reader f("graph.txt.gz");assert(f.get()==N&&f.get()==E);
        vector<U> degree(N),img(W*W);
        uint64_t last=0;
        for(U i=0;i<E;i++){
            U a=f.get(),b=f.get();
            assert(a<b&&b<N);
            uint64_t id=uint64_t(N)*a+b;
            assert(id>last);last=id;
            degree[a]++;degree[b]++;
            U x=uint64_t(a)*W/N, y=uint64_t(b)*W/N;
            img[x*W+y]++;img[y*W+x]++;
        }
        f.end();
        uint64_t total=0;
        for(U k=0;k<N;k++)assert(degree[k]==(k%halfN==H?17011177u:3u));
        for(U t:img)total+=t;assert(total==uint64_t(2)*E);
        ofstream out("matrix.u32",ios::binary);
        out.write((char*)img.data(),4*img.size());assert(out.good());
        cout<<"Checked "<<N<<" degrees and "<<E<<" strictly ordered simple edges. Matrix entries "<<total<<endl;
        return 0;
    }
    vector<U> successor(N,N);
    Reader tour(argv[1]);assert(tour.get()==N);
    U start=tour.get(), u=start;
    for(U k=1;k<=N;k++){
        U v=k==N?start:tour.get();
        assert(u<N && v<N && u!=v && successor[u]==N);successor[u]=v;u=v;
    }
    tour.end();
    Reader f("graph.txt.gz");assert(f.get()==N&&f.get()==E);
    U count=0, crossings=0;
    for(U k=0;k<E;k++){
        U a=f.get(),b=f.get();
        if(successor[a]==b||successor[b]==a){
            count++;crossings+=(a<halfN && b>=halfN);
        }
    }
    f.end();assert(count==N && crossings==2);
    for(U a:{12066341u,12066341u+halfN}){
        bool kept=successor[a]==a+1||successor[a+1]==a;
        assert(kept==(a>=halfN && string(argv[1])=="alternative.txt.gz"));
        cout<<"Edge "<<a<<" to "<<a+1<<" present "<<kept<<endl;
    }
    cout<<argv[1]<<": all "<<count<<" vertices once, all tour edges in graph, both crossings used."<<endl;
}
