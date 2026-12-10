#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <cstdlib>
#include <cstdint>
using namespace std;
using P=array<int,3>;
using T=array<int,4>;
constexpr int m=43;
struct Stat { int H,S; };
array<int,m> aps(T r,T w) {
  array<int,m>d;d.fill(100000000);d[0]=0;uint64_t used=0;
  for(int i=0;i<m;i++) {
    int u=-1,best=100000000;
    for(int j=0;j<m;j++) if(((used>>j)&1)==0&&d[j]<best){u=j;best=d[j];}
    assert(u>=0);used|=uint64_t(1)<<u;
    for(int k=0;k<4;k++){int v=u+r[k];if(v>=m)v-=m;int x=best+w[k];if(x<d[v])d[v]=x;}
  }
  return d;
}
struct Counts { long long nodes=0,pruned=0,invalid=0,bad=0; };
struct Search {
  T r;Counts ct;int p,q;
  T weights(P h)const {return {43+r[0],43*h[0]+r[1],43*h[1]+r[2],43*h[2]+r[3]};}
  Stat get(P h)const {auto d=aps(r,weights(h));Stat z{0,0};for(auto v:d){z.H=max(z.H,v);z.S+=v;}return z;}
  bool minimal(P h)const {auto w=weights(h);
    for(int k=1;k<4;k++){auto u=w;u[k]=1000000;if(aps(r,u)[r[k]]<=w[k])return false;}
    return true;
  }
  void go(P lo,P hi, Stat L, Stat U) {
    ++ct.nodes;
    long long a=0;long long vol=1;int axis=0;
    for(int i=0;i<3;i++){vol*=hi[i]-lo[i]+1;if(hi[i]-lo[i]>hi[axis]-lo[axis])axis=i;}
    a=(172LL*q-43LL*p)*L.H-5LL*q*U.S-2709LL*q+1806LL*p;
    if(a>=0){ct.pruned+=vol;return;}
    if(vol==1){ if(minimal(lo)){++ct.bad;auto w=weights(lo);cerr<<"LEAF "<<p<<"/"<<q<<" "<<m;for(int v:w)cerr<<" "<<v;cerr<<" H="<<L.H<<" S="<<L.S<<"\n";}else ++ct.invalid;return;}
    int cut=(lo[axis]+hi[axis])/2;
    auto left=hi,right=lo;left[axis]=cut;right[axis]=cut+1;
    go(lo,left,L,get(left));go(right,hi,get(right),U);
  }
};
int main(int argc,char** argv){
  int s=argc>1?atoi(argv[1]):1,t=argc>2?atoi(argv[2]):42,l=argc>3?atoi(argv[3]):8;
  long long classes=0,physical=0,supports=0,volume=0;Search neg{},record{};neg.p=0;neg.q=1;record.p=609;record.q=2122;
  for(int x=2;x<43;x++)for(int y=x+1;y<43;y++)for(int z=y+1;z<43;z++){
    const T R={1,x,y,z};auto d=aps(R,{1,2,2,2});if(*max_element(d.begin(),d.end())!=10)continue;
    ++classes;
    for(int a=s;a<=t;a++){
      ++physical;T r={a,a*x%43,a*y%43,a*z%43};
      P lo={l,l,l},hi;int j=0;bool ok=true;
      for(int i:{x,y,z}){hi[j]=(i*(43+a)-r[j+1]-1)/43;ok &= hi[j]>=lo[j];++j;}
      if(!ok)continue;
      ++supports;long long v=1;for(int k=0;k<3;k++)v*=hi[k]-lo[k]+1;volume+=v;
      neg.r=record.r=r;auto L=neg.get(lo),U=neg.get(hi);neg.go(lo,hi,L,U);record.go(lo,hi,L,U);
    }
  }
  cout<<"classes "<<classes<<" physical "<<physical<<" eligible_supports "<<supports<<" volume "<<volume<<" high_min "<<l<<"\n";
  for(auto ct:{neg.ct,record.ct})cout<<"nodes "<<ct.nodes<<" exact_pruned "<<ct.pruned<<" invalid_singleton "<<ct.invalid<<" surviving_true "<<ct.bad<<"\n";
  assert(neg.ct.pruned+neg.ct.invalid+neg.ct.bad==volume);assert(record.ct.pruned+record.ct.invalid+record.ct.bad==volume);
  return (neg.ct.bad||record.ct.bad)?3:0;
}
