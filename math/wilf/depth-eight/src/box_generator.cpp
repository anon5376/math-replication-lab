// Independent rational proof: normalize the LARGEST GENERATOR to one instead
// of diameter; one face per non-multiplicity generator, ternary boxes, Dijkstra with a linear queue.
// PASS covers all real points in a face; UNKNOWN cells are never accepted.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <set>
#include <unordered_map>
#ifndef E
#define E 6
#endif
using namespace std;using ll=long long;using U=unsigned long long;constexpr int dim=E-1;using V=array<int,dim>;const int MX=100;
int m,q,den,which,step[dim],BTS;ll nodes,bymean,bylabel;V failed;
struct Measure{int maxv,sum,chosen;};unordered_map<U,Measure>mem;
Measure metric(const V&a){
 U key=0;for(int i=0;i<dim;i++)if(i!=which)key=(key<<BTS)|a[i];auto it=mem.find(key);if(it!=mem.end())return it->second;
 int d[MX];bool seen[MX]{};fill(d,d+m,100000000);d[0]=0;
 for(int k=0;k<m;k++){int p=-1;for(int r=0;r<m;r++)if(!seen[r]&&(p==-1||d[r]<d[p]))p=r;assert(p!=-1);seen[p]=1;
  for(int i=0;i<dim;i++){int r=p+step[i];if(r>=m)r-=m;d[r]=min(d[r],d[p]+a[i]);}}
 Measure v{*max_element(d,d+m),accumulate(d,d+m,0),d[step[which]]};if(mem.size()<1000000)mem.emplace(key,v);return v;
}
bool audit(V a,V b){
 nodes++;auto u=metric(b);if(u.chosen<den){bylabel++;return true;}auto l=metric(a);
 int H=max(den,l.maxv),alin=*min_element(b.begin(),b.end()),C=(E-2)*(m-1)-2;
 if(2LL*E*(q+1)*u.sum < (2LL*(E-1)*m*(q+1)-C)*H ||
    2LL*E*(m+1)*u.sum+1LL*m*C*alin<2LL*(E-1)*m*(m+1)*H){bymean++;return true;}
 int j=0;for(int i=1;i<dim;i++)if(b[i]-a[i]>b[j]-a[j])j=i;
 int d=b[j]-a[j];if(d<=1){failed=a;return false;}assert(d%3==0);int start=a[j];
 for(int k=0;k<3;k++){auto lo=a,hi=b;lo[j]=start+k*d/3;hi[j]=start+(k+1)*d/3;if(!audit(lo,hi))return false;}return true;
}
set<V>done;int id,from,last,passed,unknown;ll nc;V R;
void sel(int k,int prev){if(k<dim){for(int x=prev+1;x<=m-dim+k;x++){R[k]=x;sel(k+1,x);}return;}
 int gg=m;for(int x:R)gg=gcd(gg,x);if(gg!=1||done.count(R))return;
 set<V>orb;for(int u=1;u<m;u++)if(gcd(u,m)==1){auto r=R;for(int&z:r)z=z*u%m;sort(r.begin(),r.end());orb.insert(r);}done.insert(orb.begin(),orb.end());
 if(id++<from||id>last)return;copy(R.begin(),R.end(),step);bool good=true;nodes=bymean=bylabel=0;
 for(which=0;which<dim&&good;which++){V lo{},hi;hi.fill(den);lo[which]=den;mem.clear();good=audit(lo,hi);}
 printf("orbit=%d size=%zu labels=",id-1,orb.size());for(int x:R)printf("%d,",x);
 printf(" %s boxes=%lld label=%lld mean=%lld\n",good?"PASS":"UNKNOWN",nodes,bylabel,bymean);fflush(stdout);passed+=good;unknown+=!good;nc+=nodes;
}
int main(int ac,char**av){if(ac<4)return 1;m=atoi(av[1]);q=atoi(av[2]);int pw=atoi(av[3]);from=ac>4?atoi(av[4]):0;last=ac>5?atoi(av[5]):1000000;assert(m<MX);den=1;for(int i=0;i<pw;i++)den*=3;BTS=1;while((1<<BTS)<=den)BTS++;assert((dim-1)*BTS<=63);sel(0,0);
 printf("summary e=%d m=%d q0=%d ternaryDen=%d orbit_total=%d passed=%d unresolved=%d face_boxes=%lld\n",E,m,q,den,id,passed,unknown,nc);}
