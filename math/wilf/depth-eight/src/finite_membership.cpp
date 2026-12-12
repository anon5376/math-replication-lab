// Independent fixed real-depth enumeration. Build the final atom from divisors of a
// required actual integer absent from the 4-atom prefix, or all primitive
// candidates if no hole. Check conductor and genus from direct bitset closure.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;using U=uint64_t;using ll=long long;using Bits=array<U,174>;
int m,B,K,g[5],stamp,mark[12000],Q;constexpr int threshold=1000000;Bits tail,all;
struct State{vector<int>w,active;Bits b;};
ll pre,cut,complete,exact,below,leaves;int least=1000000;vector<array<int,8>> witnesses;
inline void shiftclose(Bits&a,int x){for(int n=x;n<=B;n*=2){int k=n/64,j=n%64;if(j){
 for(int s=K-1;s>=k;s--){U q=a[s-k]<<j;if(s>k)q|=a[s-k-1]>>(64-j);a[s]|=q;}}
 else for(int s=K-1;s>=k;s--)a[s]|=a[s-k];}}
State extend(const State&old,int a){State v;v.w=old.w;v.b=old.b;shiftclose(v.b,a);vector<int>newr;
 for(int y:old.active)for(int x=y+a;x<=B;x+=a){int r=x%m;if(v.w[r]>B)newr.push_back(r);v.w[r]=min(v.w[r],x);}
 v.active.reserve(old.active.size()+newr.size());for(int y:old.active)v.active.push_back(v.w[y%m]);for(int r:newr)v.active.push_back(v.w[r]);sort(v.active.begin(),v.active.end());return v;}
bool enough(const vector<int>&v,int z,int k){
 int n=0;for(int j=0;j*z<=B;j++){int f=k==1?1:k==2?j+1:k==3?(j+1)*(j+2)/2:(j+1)*(j+2)*(j+3)/6;
 n+=f*(upper_bound(v.begin(),v.end(),B-j*z)-v.begin());if(n>=m)return true;}return false;
}
void finish(const State&old,int x){leaves++;auto b=old.b;shiftclose(b,x);
 for(int j=(Q*m)/64;j<K;j++)if((b[j]&tail[j])!=tail[j])return;complete++;
 int gap=0,F=-1;for(int j=0;j<K;j++){U r=all[j]&~b[j];gap+=__builtin_popcountll(r);if(r)F=64*j+63-__builtin_clzll(r);}
 int c=F+1;if(c<=(Q-1)*m)return;assert(c<=Q*m);exact++;int W=4*c-5*gap;
 if(W<0){printf("NEGATIVE %d %d %d %d %d %d %d %d\n",m,g[1],g[2],g[3],x,c,c-gap,W);fflush(stdout);exit(4);}
 if(W<=threshold)below++;
 if(W<=least){if(W<least){witnesses.clear();least=W;}witnesses.push_back({m,g[1],g[2],g[3],x,c,c-gap,W});}
}
void dfs(const State&old,int last,int rem){
 int n=0;for(int w:old.active)if(w<=(Q-1)*m)n+=1+((Q-1)*m-w)/m;
 if(5*n-Q*m>threshold){cut++;return;} // threshold exceeds all possible Wilf numbers in the advertised ranges
 if(rem>1){for(int x=last+1;x<=B-rem+1;x++){if(old.w[x%m]<=x)continue;if(!enough(old.active,x,rem))break;g[5-rem]=x;dfs(extend(old,x),x,rem-1);}return;}
 pre++;int lo=last+1,hi=B+1;if(lo>B||!enough(old.active,lo,1))return;
 while(hi-lo>1){int z=(lo+hi)/2;if(enough(old.active,z,1))lo=z;else hi=z;}int xmax=lo,missing=-1;
 for(int r=0;r<m;r++)if(old.w[r]>B){missing=Q*m+r;break;}
 if(missing<0){if(old.active.back()<=Q*m-1)return;for(int x=last+1;x<=xmax;x++)if(old.w[x%m]>x)finish(old,x);return;}
 ++stamp;if(stamp==2000000000){fill(mark,mark+12000,0);stamp=1;}
 for(int w:old.active){if(w>missing-last-1)break;
  for(int y=w;y<=missing-last-1;y+=m){int delta=missing-y;
   for(int k=1;k*(last+1)<=delta;k++){if(delta%k)continue;int x=delta/k;if(x>xmax||mark[x]==stamp||old.w[x%m]<=x)continue;
    mark[x]=stamp;finish(old,x);}}
 }
}
int main(int ac,char**av){if(ac!=4)return 1;Q=atoi(av[1]);int ml=atoi(av[2]),mh=atoi(av[3]);assert(Q>=4&&Q<=8&&ml>=5&&mh<=495);
 for(m=ml;m<=mh;m++){B=(Q+1)*m-1;K=1+B/64;tail.fill(0);all.fill(0);State v;v.w.assign(m,B+1);v.w[0]=0;v.active={0};v.b.fill(0);v.b[0]=1;shiftclose(v.b,m);
  for(int a=0;a<=B;a++){all[a/64]|=1ULL<<(a%64);if(a>=Q*m)tail[a/64]|=1ULL<<(a%64);}
  g[0]=m;dfs(v,m,4);printf("m=%d pre=%lld prefix_cost_cuts=%lld final_candidates=%lld depth_le=%lld exact_depth=%lld at_or_below_threshold=%lld running_leaf_min=%d\n",m,pre,cut,leaves,complete,exact,below,least);fflush(stdout);
 }
 printf("RESULT m=%d..%d threshold=%d min_among_scored=%d ties=%zu\n",ml,mh,threshold,least,witnesses.size());for(auto a:witnesses){printf("CANDIDATE");for(int b:a)printf(" %d",b);puts("");}
}
