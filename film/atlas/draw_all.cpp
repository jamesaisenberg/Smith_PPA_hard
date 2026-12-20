// Rasterize every edge. The two halves are identical, so draw one and reflect it.
// Coordinates fall in a 2048 square. Identical projected segments are batched.
#include <cstdint>
#include <cstdio>
#include <cmath>
#include <vector>
#include <algorithm>
#include <cassert>
using namespace std;
using U=uint32_t;
using L=uint64_t;
const U W=2048, center=W/2, root=11990162, hub=17011825, V=34023002;
const double pi=acos(-1.0);
U pos(double x,double y){return U(lround(y))*W+U(lround(x));}
U circle(double x,double y,double r,double t){return pos(x+r*cos(t),y+r*sin(t));}
vector<float> buf(W*W);
L touched=0;
void line(U u,U v,U wt){
    touched+=wt;
    int x=u%W,y=u/W,dx=int(v%W)-x,dy=int(v/W)-y;
    int n=max(abs(dx),abs(dy));
    if(!n){buf[u]+=wt;return;}
    int64_t a=(int64_t(x)<<20)+(1<<19),b=(int64_t(y)<<20)+(1<<19);
    int64_t da=1048576LL*dx/n,db=1048576LL*dy/n;
    for(int i=0;i<=n;i++,a+=da,b+=db) buf[(b>>20)*W+(a>>20)]+=wt;
}
void flush(const char*name){
    FILE *f=fopen(name,"wb");assert(f);fwrite(buf.data(),4,buf.size(),f);fclose(f);
    fill(buf.begin(),buf.end(),0);
}
int main(){
    vector<U> pts(V),ports(V-hub);
    FILE*f=fopen("ports.u32","rb");assert(f&&fread(ports.data(),4,ports.size(),f)==ports.size());fclose(f);
    for(U i=0;i<root;i++) pts[i]=circle(center,center,932,2*pi*i/root);
    pts[root]=pos(2018,1210);pts[hub]=pos(2018,838);
    for(U j=1;j<ports.size();j++)pts[hub+j]=circle(center,center,751,2*pi*(j-1)/(ports.size()-1));
    U bit,m,a,b; double x,y,r;
    for(U i=0;i<root;i++)line(pts[i],pts[(i+1)%root],1);
    line(pts[root],pts[0],1);
    flush("root.f32");
    while(scanf("%u %u %u %u %lf %lf %lf",&bit,&m,&a,&b,&x,&y,&r)==7){
        for(U j=a;j<b;j++)pts[j]=circle(x,y,r,2*pi*(j-a)/(b-a));
        for(U j=a;j<b;j++)line(pts[j],pts[j+1==b?a:j+1],1);
        if(bit==122)line(pts[a+19],pts[a+25],1);
        line(pts[m],pts[a],1);
    }
    flush("storage.f32");
    for(U i=1;i<ports.size();i+=2)line(pts[hub+i],pts[hub+i+1],1);
    flush("pairs.f32");
    vector<L> batched;
    for(U j=1;j<ports.size();j++){
        if(j==1||pts[hub+j]!=pts[hub+j-1]){
            U last=j+1;
            while(last<ports.size()&&pts[hub+last]==pts[hub+j])last++;
            line(pts[hub],pts[hub+j],last-j);
        }
        batched.push_back((L(pts[hub+j])<<32)+pts[ports[j]]);
    }
    flush("spokes.f32");
    sort(batched.begin(),batched.end());
    for(size_t i=0,j;i<batched.size();i=j){
        j=i+1;while(j<batched.size()&&batched[j]==batched[i])j++;
        line(batched[i]>>32,U(batched[i]),j-i);
    }
    flush("wires.f32");
    assert(touched==59540089);
    printf("Projected %llu edges per half, plus two crossings = %llu edges\n",
           (unsigned long long)touched,(unsigned long long)(touched*2+2));
}
