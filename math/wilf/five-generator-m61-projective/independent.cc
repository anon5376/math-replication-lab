#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
using namespace std;
constexpr int m=61,L=256;
using P=array<int,3>;
using V=array<int,m>;
struct Labels{V d;int h,s;};
Labels shortest(P residue,P prices,int skip=-1,int cost0=L){
  const array<int,4> r={1,residue[0],residue[1],residue[2]};
  const array<int,4> g={cost0,prices[0],prices[1],prices[2]};
  Labels out{};out.d.fill(1<<28);out.d[0]=0;uint64_t used=0;
  for(int j=0;j<m;j++){
    int u=-1,v=1<<28;
    for(int i=0;i<m;i++)if(!(used>>i&1)&&out.d[i]<v){u=i;v=out.d[i];}
    assert(u>=0);used|=uint64_t(1)<<u;out.h=v;out.s+=v;
    for(int k=0;k<4;k++){if(k==skip)continue;int z=u+r[k];if(z>=m)z-=m;out.d[z]=min(out.d[z],v+g[k]);}
  }
  return out;
}
bool covers(int lower,const Labels& upper){
  if(3599LL*lower>=80LL*upper.s)return true;
  V s=upper.d;
  // The slope 3599 - 80*(number of labels larger than D) first becomes
  // nonnegative once at least 17 labels are no larger than D.
  nth_element(s.begin(),s.begin()+16,s.end());
  const int x=max(lower,s[16]);long long z=0;
  for(int n:s)z+=min(n,x);
  return 3599LL*x>=80LL*z;
}
struct Ledger {long long roots=0,steps=0,bound=0,redundant=0,empty=0;};
void visit(P r,P a,P b,Ledger& n,bool near){
  ++n.steps;
  if(near){
    a[1]=max(a[1],a[0]);a[2]=max(a[2],a[0]);
    b[0]=min({b[0],b[1],b[2]});
    for(int i=0;i<3;i++)if(a[i]>b[i]){++n.empty;return;}
  }
  const int low=shortest(r,a).h;
  if(covers(low,shortest(r,b))){++n.bound;return;}
  {
    const P old=b;
    // Use simultaneous omissions at the old corner, not sequential narrowing.
    for(int i=0;i<3;i++){
      const int omit=shortest(r,old,i+1).d[r[i]];
      if(a[i]>=omit){++n.redundant;return;}
      b[i]=min(b[i],omit);
    }
    if(near)b[0]=min({b[0],b[1],b[2]});
    if(b!=old&&covers(low,shortest(r,b))){++n.bound;return;}
  }
  int k=0;
  for(int i=1;i<3;i++)if(1LL*(b[i]-a[i])*a[k]>1LL*(b[k]-a[k])*a[i])k=i;
  if(b[k]-a[k]<2) {
    for(int i=0;i<3;i++)if(b[i]-a[i]>=2){k=i;break;}
    if(b[k]-a[k]<2){cerr<<"unresolved "<<near<<" "<<r[0]<<" "<<r[1]<<" "<<r[2]<<"\n";abort();}
  }
  P hi=b,lo=a;const int mid=(a[k]+b[k])/2;hi[k]=lo[k]=mid;
  visit(r,a,hi,n,near);visit(r,lo,b,n,near);
}
int main(){
  for(bool near:{true,false}){
    Ledger n;long long done=0,skipped=0;int best=shortest({5,14,15},{66,75,76},-1,62).h;assert(best==360);
    for(int a=2;a<m;a++)for(int b=2;b<m;b++)if(b!=a)for(int c=b+1;c<m;c++)if(c!=a&&(near||a<b)){
      ++n.roots;P r={a,b,c};
      if(near){
        int ub=1<<28,uc=1<<28;
        for(int j=0;j<m;j++){
          const int i=(b-a*j % m+m)%m,k=(c-a*j % m+m)%m;
          ub=min(ub,L*i+384*j);uc=min(uc,L*k+384*j);
        }
        assert(min(ub,uc)>=384);
        visit(r,{L,L,L},{384,ub,uc},n,true);
      }else {int h=shortest(r,{L,L,L}).h;assert(h>=5*L);for(int x=1;x<m;x++){
        const int f=m+x;if((h/L)*f>best){skipped++;continue;}
        const P g={f+x*(a-1)%m,f+x*(b-1)%m,f+x*(c-1)%m};
        best=min(best,shortest(r,g,-1,f).h);done++;
      }visit(r,{384,384,384},{a*L,b*L,c*L},n,false);}
    }
    if(!near){assert(best==360&&done+skipped==1950540);cout<<"Compact minimum: "<<best<<" with "<<done<<" exact and "<<skipped<<" safe exclusions."<<endl;}
    assert(n.roots==(near?97527:32509));
    assert(n.steps==2*(n.bound+n.redundant+n.empty)-n.roots);
    cout<<(near?"near":"wide")<<" roots="<<n.roots<<" branches="<<n.steps<<" mass="<<n.bound<<" strict_omission="<<n.redundant<<" empty="<<n.empty<<endl;
  }
}
