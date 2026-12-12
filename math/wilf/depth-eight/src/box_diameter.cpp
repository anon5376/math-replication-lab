// Cover normalized positive generator weight directions on cyclic groups by integer
// dyadic boxes. PASS is an exact real-relaxation exclusion. UNRESOLVED is not a pass.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <set>
#include <unordered_map>
#include <vector>
#ifndef E
#define E 6
#endif
using namespace std;using ll=long long;using U=unsigned long long;constexpr int dim=E-1;using A=array<int,dim>;
constexpr int MAXM=128,INF=1000000000;int m,L,P,q0,dj[dim],ord[dim][MAXM];A R,failL,failH;ll visits,cert_h,cert_n;
struct Met{int H,sum;};unordered_map<U,Met>cache;
U key(const A&a){U z=0;for(int x:a)z=(z<<(P+1))+x;return z;}
Met metric(const A&a){U ky=key(a);auto it=cache.find(ky);if(it!=cache.end())return it->second;
 int w[MAXM];fill(w,w+m,INF);w[0]=0;for(int j=0;j<dim;j++){
  int count=m/dj[j];for(int c=0;c<dj[j];c++){int b=c*count,root=b;for(int h=1;h<count;h++)if(w[ord[j][b+h]]<w[ord[j][root]])root=b+h;
   int off=root-b;int cur=ord[j][root];if(w[cur]>=INF)continue;for(int h=1;h<count;h++){if(++off==count)off=0;int n=ord[j][b+off];w[n]=min(w[n],w[cur]+a[j]);cur=n;}
  }}
 Met s{*max_element(w,w+m),accumulate(w,w+m,0)};if(cache.size()<1500000)cache.emplace(ky,s);return s;
}
bool covers(const A&lo,const A&hi){
 ++visits;auto l=metric(lo),h=metric(hi);
 if(l.H>L||h.H<L){cert_h++;return true;}int amin=*min_element(hi.begin(),hi.end());
 // From H>= (q0+1)m and H>= (m+1)/min(normalized_generator_weight).
 if(2LL*E*(q0+1)*h.sum < (2LL*(E-1)*m*(q0+1)-(E-2)*(m-1)+2)*L ||
    2LL*E*(m+1)*h.sum+1LL*m*((E-2)*(m-1)-2)*amin < 2LL*(E-1)*m*(m+1)*L){cert_n++;return true;}
 int i=0;for(int j=1;j<dim;j++)if(hi[j]-lo[j]>hi[i]-lo[i])i=j;
 if(hi[i]-lo[i]<=1){failL=lo;failH=hi;return false;}
 int mid=(lo[i]+hi[i])/2;auto h1=hi,l1=lo;h1[i]=mid;l1[i]=mid;return covers(lo,h1)&&covers(l1,hi);
}
set<A> seen;int id,from,until,passed,failed;ll pv;
void selections(int i,int last){if(i<dim){for(int x=last+1;x<=m-dim+i;x++){R[i]=x;selections(i+1,x);}return;}
 int gg=m;for(int x:R)gg=gcd(gg,x);if(gg!=1||seen.count(R))return;
 set<A>orb;for(int k=1;k<m;k++)if(gcd(k,m)==1){auto n=R;for(int&x:n)x=x*k%m;sort(n.begin(),n.end());orb.insert(n);seen.insert(n);}
 if(id++<from||id>until)return;cache.clear();visits=cert_h=cert_n=0;
 for(int j=0;j<dim;j++){dj[j]=gcd(R[j],m);int t=0;for(int seed=0;seed<dj[j];seed++){int r=seed;for(int n=0;n<m/dj[j];n++){ord[j][t++]=r;r=(r+R[j])%m;}}}
 A lo{},hi;hi.fill(L);bool ok=covers(lo,hi);passed+=ok;failed+=!ok;pv+=visits;
 printf("orbit=%d size=%zu labels=",id-1,orb.size());for(int x:R)printf("%d,",x);
 printf(" result=%s boxes=%lld by_diameter=%lld by_mean=%lld\n",ok?"PASS":"UNRESOLVED",visits,cert_h,cert_n);fflush(stdout);
}
int main(int ac,char**av){if(ac!=6)return 1;m=atoi(av[1]);q0=atoi(av[2]);P=atoi(av[3]);from=atoi(av[4]);until=atoi(av[5]);
 assert(m<MAXM&&dim*(P+1)<=63);L=1<<P;selections(0,0);
 printf("summary e=%d m=%d q0=%d denom=%d orbits=%d passed=%d unresolved=%d boxes=%lld\n",E,m,q0,L,id,passed,failed,pv);}
