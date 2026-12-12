#include <cstdlib>
// All integral semigroups at m=19, e=6, c<=18m with the single exceptional
// residue orbit; search all 18 parts, not just a relabelled integer semigroup.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <set>
using namespace std;using U=uint64_t;using ll=long long;constexpr int m=19,q=18,H=(q+1)*m-1,K=H/64+1;using S=array<U,K>;using V=array<int,5>;
S all,tail;V v,gg;ll tot=0,band=0,prim=0;int best=999999;array<int,10>witness{};
inline bool mem(const S&a,int x){return a[x/64]>>(x%64)&1;}
inline void gen(S&a,int z){for(int x=z;x<=H;x*=2){int k=x/64,p=x%64;if(!p)for(int i=K-1;i>=k;i--)a[i]|=a[i-k];else for(int i=K-1;i>=k;i--){U t=a[i-k]<<p;if(i>k)t|=a[i-k-1]>>(64-p);a[i]|=t;}}}
void go(int j,const S&a){if(j<5){for(int k=1;k<=q;k++){gg[j]=k*m+v[j];if(mem(a,gg[j]))continue;auto b=a;gen(b,gg[j]);go(j+1,b);}return;}
 ++tot;for(int k=(q*m)/64;k<K;k++)if((a[k]&tail[k])!=tail[k])return;
 int gaps=0,F=-1;for(int k=0;k<K;k++){U h=all[k]&~a[k];gaps+=__builtin_popcountll(h);if(h)F=64*k+63-__builtin_clzll(h);}int c=F+1;if(c<=3*m)return;band++;
 for(int x:gg){if(mem(a,x-m))return;for(int y:gg)if(x>y&&mem(a,x-y))return;}++prim;
 int n=c-gaps,W=6*n-c;V s=gg;sort(s.begin(),s.end());array<int,10>r{19,s[0],s[1],s[2],s[3],s[4],c,n,gaps,W};if(W<best||(W==best&&r<witness)){best=W;witness=r;}
 if(W<0){printf("NEGATIVE");for(int t:r)printf(" %d",t);puts("");exit(4);}
}
int main(){set<V>o;for(int k=1;k<19;k++){auto s=V{1,3,12,14,15};for(auto&x:s)x=x*k%m;sort(s.begin(),s.end());o.insert(s);}assert(o.size()==18);
 S b{};b[0]=1;gen(b,m);for(int i=0;i<=H;i++){all[i/64]|=1ULL<<(i%64);if(i>=q*m)tail[i/64]|=1ULL<<(i%64);}
 for(auto s:o){v=s;go(0,b);}printf("supports=%zu candidate_assignments=%lld tested_leaves=%lld c_in_band=%lld primitive_semigroups=%lld min=%d witness",o.size(),18LL*18*18*18*18*18,tot,band,prim,best);for(int x:witness)printf(" %d",x);puts("");
}
