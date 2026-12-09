#include <cstdlib>
// Independent complete k_i choices in reverse residue order; modular minima
// and irreducible Apéry tests. No bitset, candidate reordering, or inferred orbit preservation.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <numeric>
#include <set>
using namespace std;constexpr int M=19;using W=array<int,M>;using V=array<int,5>;
long long choices=0,prim=0;int best=999999;array<int,10>win{};V r,g;
void visit(int j,const W&old){if(j<5){int rr=r[j];
 for(int a=18*M+rr;a>M;a-=M){g[j]=a;W w=old;
  int p=min_element(w.begin(),w.end())-w.begin();for(int k=1;k<M;k++){int v=(p+rr)%M;w[v]=min(w[v],w[p]+a);p=v;}
  visit(j+1,w);}return;}
 choices++;int H=*max_element(old.begin(),old.end()),c=H-M+1;if(c<=3*M||c>18*M)return;
 for(int i=0;i<5;i++){if(old[r[i]]!=g[i])return;for(int j=0;j<5;j++)if(j!=i&&g[j]+old[(r[i]-r[j]+M)%M]<=g[i])return;}
 ++prim;int sum=accumulate(old.begin(),old.end(),0),genus=(sum-M*(M-1)/2)/M;assert((sum-M*(M-1)/2)==M*genus);int n=c-genus,v=6*n-c;auto gg=g;sort(gg.begin(),gg.end());
 array<int,10>w{M,gg[0],gg[1],gg[2],gg[3],gg[4],c,n,genus,v};if(v<best||(v==best&&w<win)){best=v;win=w;}if(v<0){for(int q:w)printf(" %d",q);puts("");exit(3);}
}
int main(){set<V>o;for(int j=1;j<M;j++){V v{j,3*j%M,12*j%M,14*j%M,15*j%M};sort(v.rbegin(),v.rend());o.insert(v);}assert(o.size()==18);
 W base;base.fill(10000000);base[0]=0;for(auto v:o){r=v;visit(0,base);}printf("supports=%zu all_assignments=%lld primitive_semigroups=%lld min=%d witness",o.size(),choices,prim,best);for(int t:win)printf(" %d",t);puts("");}
