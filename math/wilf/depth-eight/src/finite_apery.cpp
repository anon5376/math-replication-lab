#include <cstdlib>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
// Each candidate fourth residue s gives a monotone series A,A+m,...
// A top interval hole r is repairable iff some k>=1 has k*a+old[r-k*s]<=q*m+r.
// Derive the maximal valid a for each s by taking min over holes of these maxima.
// In particular, empty holes imposes no restriction on a. Different from selecting
// completions of a particular integer n by divisor generation. All upper caps used
// below are necessary conditions only. Both integer membership and sums are exact.
using namespace std;
int q; long long total,exact,emptyold,emptyvalid,emptyexact,cap,outer;
long long best=1LL<<50;array<int,8>wtn{};
static int h(int B,int x,int y,int z,int a) {
 int n=0;for(int s=0;s<=B;s+=a)for(int t=s;t<=B;t+=z)for(int u=t;u<=B;u+=y)n+=1+(B-u)/x;return n;
}
static void run(int m){
 int B=(q+1)*m-1,top=q*m,INF=B+1;
 vector<int> wx(m),wy(m),w(m),sorted,holes,wordold(m);
 for(int x=m+1;x<=B-3&&h(B,x,x+1,x+2,x+3)>=m;++x) {
  if(x%m==0)continue;fill(wx.begin(),wx.end(),INF);
  for(int t=0;t<=B;t+=x)wx[t%m]=min(wx[t%m],t);
  for(int y=x+1;y<=B-2&&h(B,x,y,y+1,y+2)>=m;++y){
   if(wx[y%m]<=y)continue;fill(wy.begin(),wy.end(),INF);
   vector<int> bxy;
   for(int t=0;t<=B;t+=y)for(int u=t;u<=B;u+=x)wy[u%m]=min(wy[u%m],u);
   for(int v:wy)if(v<=B)bxy.push_back(v);
   for(int z=y+1;z<=B-1&&h(B,x,y,z,z+1)>=m;++z){
    if(wy[z%m]<=z)continue;++outer;
    copy(wy.begin(),wy.end(),w.begin());
    for(int az=z;az<=B;az+=z)for(int u:bxy)if(u+az<=B){int v=u+az;w[v%m]=min(w[v%m],v);}
    sorted.clear();holes.clear();for(int r=0;r<m;++r)if(w[r]<=B)sorted.push_back(w[r]);else holes.push_back(r);
    sort(sorted.begin(),sorted.end());if(holes.empty())++emptyold;
    // Sum of number of old minima fitting after k copies of the new generator.
    auto feasible=[&](int a){
     int nr=sorted.size();for(int kk=a;kk<=B && nr<m;kk+=a)
      nr+=upper_bound(sorted.begin(),sorted.end(),B-kk)-sorted.begin();return nr>=m;
    };
    if(!feasible(z+1))continue;
    int lo=z+1,hi=B+1;while(hi>lo+1){int mid=(hi+lo)>>1;if(feasible(mid))lo=mid;else hi=mid;}int ua=lo;
    for(int a0=z+1;a0<=ua&&a0<=z+m;++a0){
     int s=a0%m;
     int largest=min(ua,w[s]-1);if(a0>largest)continue;
     // Maintain upper as a valid candidate in congruence s. Handle k via
     // stepping the old residue backwards; k is bounded by the tested numerator.
     int upper=a0+(largest-a0)/m*m;
     for(int r:holes){
      int nr=top+r, rr=r, K=nr/a0, maxA=-1;
      for(int k=1;k<=K;++k){
       if((rr-=s)<0)rr+=m;
       int budget=nr-w[rr];
       if(budget>=k*upper){maxA=upper;break;}
       if(budget>=a0*k)maxA=max(maxA,budget/k);
      }
      if(maxA<a0){upper=-1;break;}
      upper=a0+(min(upper,maxA)-a0)/m*m;
     }
     if(upper<0)continue;
     for(int a=a0;a<=upper;a+=m){
      ++total;if(holes.empty())++emptyvalid;
      // Compute full Apéry set by adding the new generator along cycles modulo m;
      // collapsing old generators into w already yields min_k(w[r-k*s]+ka).
      // Relaxing once per occupied cycle from its minimum works by one sweep.
      copy(w.begin(),w.end(),wordold.begin());
      int cd=gcd(s,m);
      for(int seed=0;seed<cd;++seed){
       int rmin=seed;for(int r=seed+cd;r<m;r+=cd)if(wordold[r]<wordold[rmin])rmin=r;
       assert(wordold[rmin]!=INF);
       int r=rmin, prev=wordold[rmin];
       for(int j=cd;j<m;j+=cd){
        if((r+=s)>=m)r-=m;wordold[r]=min(wordold[r],prev+a);prev=wordold[r];
       }
      }
      int H=*max_element(wordold.begin(),wordold.end());assert(H<=B);
      int c=H-m+1;if(c<=(q-1)*m)continue;
      ++exact;if(holes.empty())++emptyexact;
      int sum=accumulate(wordold.begin(),wordold.end(),0);
      int twice=2*sum-m*(m-1);assert(twice%(2*m)==0);
      int L=c-twice/(2*m);int W=5*L-c;
      if(W<best ||(W==best && array<int,8>{m,x,y,z,a,c,L,W}<wtn)){best=W;wtn={m,x,y,z,a,c,L,W};}if(W<0){cerr<<"NEGATIVE: ";for(auto v:{m,x,y,z,a,c,L,W})cerr<<v<<" ";cerr<<endl;exit(4);}
     }
    }
   }
  }
 }
}
int main(int argc,char**v){q=argc>1?atoi(v[1]):7;int low=argc>2?atoi(v[2]):19,high=argc>3?atoi(v[3]):330;
 assert(1<=q&&q<=8&&5<=low&&high<=495);for(int m=low;m<=high;++m)run(m);
 cout<<"q "<<q<<" m "<<low<<" "<<high<<" prefixes "<<outer<<" depth_le "<<total<<" exact "<<exact
 <<" nohole_prefixes "<<emptyold<<" nohole_valid "<<emptyvalid<<" nohole_exact "<<emptyexact<<" witness";
 for(int i:wtn)cout<<" "<<i;cout<<endl;}
