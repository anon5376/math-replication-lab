#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
constexpr int m=43;
using G=vector<int>;
using P=array<int,2>;
array<int,m> apery(const G& g) {
  constexpr int inf=10000000;
  array<int,m>d;d.fill(inf);d[0]=0;uint64_t seen=0;
  for(int i=0;i<m;i++){
    int u=-1,v=inf;
    for(int j=0;j<m;j++)if((seen>>j&1)==0&&d[j]<v){u=j;v=d[j];}
    assert(u>=0);seen|=uint64_t(1)<<u;
    for(int a:g){const int q=(u+a)%m;d[q]=min(d[q],v+a);}
  }
  return d;
}
struct HS {int h,s;};
HS stats(const G& g){auto a=apery(g);HS z{0,0};for(int x:a){z.h=max(z.h,x);z.s+=x;}return z;}
pair<int,int> cw(const G& g){auto z=stats(g);return {z.h-42,4*(z.h-42)-5*(z.s/m-21)};}
bool primitive(const G& g) {
 for(int k=2;k<int(g.size());k++){G c(g);c.erase(c.begin()+k);if(apery(c)[g[k]%m]<=g[k])return false;}
 return true;
}
long long supports2=0,volume2=0,checked2[2]={},remaining2[2]={};
struct Two {
  G l;P r;
  G g(P x)const{return {l[0],l[1],m*x[0]+r[0],m*x[1]+r[1]};}
  void box(P a,P b,HS L,HS U,int todo)const {
    long long V=1LL*(b[0]-a[0]+1)*(b[1]-a[1]+1);
    const long long raw=172LL*L.h-5LL*U.s-2709-43LL*128;
    const long long rat=(172*25LL-43*11LL)*L.h-5*25LL*U.s-2709*25LL+1806*11LL;
    for(int i=0;i<2;i++)if((todo>>i&1)&&((i==0?raw:rat)>=0)){checked2[i]+=V;todo^=1<<i;}
    if(!todo)return;
    if(V==1){
      const G z=g(a);const bool real=primitive(z);
      for(int i=0;i<2;i++)if(todo>>i&1){if(real){remaining2[i]++;auto [c,w]=cw(z);cerr<<c<<" "<<w<<"\n";}else checked2[i]++;}
      return;
    }
    const int i=(b[1]-a[1]>b[0]-a[0]);const int cut=(a[i]+b[i])/2;
    P left=b,right=a;left[i]=cut;right[i]=cut+1;
    box(a,left,L,stats(g(left)),todo);box(right,b,stats(g(right)),U,todo);
  }
};
long long n3=0,n4=0;int w3=100000,w4=100000,rw3=100000,rw4=100000,rc3=1,rc4=1;
void record(G g,int light){
  const auto [c,w]=cw(g);assert(c>0);
  long long& n=light==3?n3:n4;int& wr=light==3?w3:w4;int& rw=light==3?rw3:rw4;int& rc=light==3?rc3:rc4;
  n++;wr=min(wr,w);if(1LL*w*rc<1LL*rw*c){rw=w;rc=c;}
}
int main(){
  assert(primitive({45,63,93,110})&&primitive({68,77,132,133}));
  assert((cw({45,63,93,110})==pair<int,int>{257,128}));
  assert((cw({68,77,132,133})==pair<int,int>{375,165}));
  for(int a=1;a<m;a++)for(int b=a+1;b<m;b++){
   const G l={m+a,m+b};const auto cap=apery(l);
   for(int c=1;c<m;c++)if(c!=a&&c!=b)for(int d=c+1;d<m;d++)if(d!=a&&d!=b){
    const P hi={(cap[c]-c)/m-1,(cap[d]-d)/m-1},lo={2,2};if(hi[0]<2||hi[1]<2)continue;
    ++supports2;volume2+=1LL*(hi[0]-1)*(hi[1]-1);
    const Two problem{l,{c,d}};problem.box(lo,hi,stats(problem.g(lo)),stats(problem.g(hi)),3);
   }
  }
  assert(supports2==623256&&volume2==43817995);
  for(int i=0;i<2;i++){assert(remaining2[i]==0&&checked2[i]==volume2);}
  cout<<"2 first "<<supports2<<" supports; "<<volume2<<" capped tuples; W >= 128; W/c >= 11/25."<<endl;
  for(int a=1;a<m;a++)for(int b=a+1;b<m;b++)for(int c=b+1;c<m;c++){
    G g={m+a,m+b,m+c};const auto cap=apery(g);
    for(int d=1;d<m;d++)if(d!=a&&d!=b&&d!=c)
     for(int h=2;h<=(cap[d]-d)/m-1;h++)record({m+a,m+b,m+c,m*h+d},3);
    for(int d=c+1;d<m;d++)record({m+a,m+b,m+c,m+d},4);
  }
  assert(n3==1714240&&w3==108&&rw3*139==66*rc3);
  assert(n4==111930&&w4==79&&rw4*9==4*rc4);
  cout<<"3 first "<<n3<<" genuine semigroups; W >= "<<w3<<"; W/c >= 66/139."<<endl;
  cout<<"4 first "<<n4<<" genuine semigroups; W >= "<<w4<<"; W/c >= 4/9."<<endl;
}
