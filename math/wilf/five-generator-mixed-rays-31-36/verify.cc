#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <queue>
#include <vector>
using namespace std;
constexpr int P=8192;
struct Stats{long long proposals=0,skipg=0,skipd=0,rays=0,early=0,eelig=0,telig=0,ed=0,td=0,bad=0;int gate=1,ew=100000,gW=100000;};
struct Min{int c=1,w=1000000,k=0,m=0;array<int,4> r{},d{};};
int ceildiv(long long a,int b){return int(a/b+(a%b>0));}
pair<int,int> actual(int m,array<int,4> g){
 static array<unsigned char,50000> B;B[0]=1;int run=0,n=1;
 for(int x=1;x<(int)B.size();x++){
  B[x]=(x>=m&&B[x-m])||(x>=g[0]&&B[x-g[0]])||(x>=g[1]&&B[x-g[1]])||(x>=g[2]&&B[x-g[2]])||(x>=g[3]&&B[x-g[3]]);
  if(B[x]){n++;if(++run==m)return {x+1-m,n-m};}else run=0;
 }
 assert(false);return {};
}
void consider(Min& z,int m,array<int,4> r,array<int,4> d,int k,int c,int w,int mode){
 if((mode==0&&w<z.w)||(mode!=0&&(long long)w*z.c<(long long)z.w*c))z={c,w,k,m,r,d};
}
int main(){
 Stats S;Min raw,R,deepRaw,deepRatio;int slopeW=100000,slopeC=1;
 for(int m=31;m<=36;m++){
  Stats s;
  for(int i=1;i<m-3;i++)for(int j=i+1;j<m-2;j++)for(int u=j+1;u<m-1;u++)for(int v=u+1;v<m;v++){
   array<int,4> r{i,j,u,v};s.proposals+=14;
   if(gcd(gcd(gcd(gcd(m,i),j),u),v)!=1){s.skipg+=14;continue;}
   for(int mask=1;mask<15;mask++){
    array<int,4>d;for(int t=0;t<4;t++)d[t]=1+((mask>>t)&1);
    bool redundant=false;
    for(int t=0;t<4;t++)if(d[t]==2)for(int j=0;j<4;j++)if(d[j]==1)for(int k=j;k<4;k++)if(d[k]==1&&r[t]==r[j]+r[k])redundant=true;
    if(redundant){s.skipd++;continue;}s.rays++;
    array<int,36>Z;Z.fill(10000000);Z[0]=0;using Q=pair<int,int>;priority_queue<Q,vector<Q>,greater<Q>> heap;heap.push({0,0});
    while(!heap.empty()){auto [val,h]=heap.top();heap.pop();if(val!=Z[h])continue;for(int l=0;l<4;l++){int w=val+d[l]*P+r[l],f=(h+r[l])%m;if(w<Z[f]){Z[f]=w;heap.push({w,f});}}}
    int T=0,I=0,D=0,B=0,K=1;
    for(int h=0;h<m;h++){int l=Z[h]/P,i=Z[h]%P;T+=l;I+=i;if(l>D){D=l;B=i;}else if(l==D)B=max(B,i);}
    for(int h=0;h<m;h++){
      int l=Z[h]/P,i=Z[h]%P;
      if(l<D&&i>B)K=max(K,ceildiv(i-B,m*(D-l)));
      for(int a=0;a<4;a++){
        const int f=(h+r[a])%m,x=l+d[a]-Z[f]/P,y=i+r[a]-Z[f]%P;
        assert(x>0||(x==0&&y>=0));
        if(y<0)K=max(K,ceildiv(-y,m*x));
      }
    }
    assert((I-m*(m-1)/2)%m==0);
    int G=(I-m*(m-1)/2)/m,a=m*D,b=B-m+1,sw=4*a-5*T,bw=4*b-5*G;
    if((long long)sw*slopeC<(long long)slopeW*a){slopeW=sw;slopeC=a;}
    s.gate=max(s.gate,K);s.gW=min(s.gW,sw*K+bw);assert(sw>0&&sw*K+bw>0);
    auto record=[&](int k,int c,int w){consider(raw,m,r,d,k,c,w,0);consider(R,m,r,d,k,c,w,1);if(c>8*m){consider(deepRaw,m,r,d,k,c,w,0);consider(deepRatio,m,r,d,k,c,w,1);}};
    for(int k=1;k<K;k++){
      array<int,4> g;for(int x=0;x<4;x++)g[x]=m*k*d[x]+r[x];
      auto [c,n]=actual(m,g);int ge=c-n,w=5*n-c;s.early++;s.ew=min(s.ew,w);if(w<=0)s.bad++;
      if(c>4*m&&ge>(c%m?100:120)&&c+m-1<1250*m){s.eelig++;if(c>8*m)s.ed++;record(k,c,w);}
    }
    const int h=(1250*m-1-B)/a;
    const int lo=max({K,ceildiv(4*m+1-b,a),ceildiv((b%m?101:121)-G,T)}),ld=max(lo,ceildiv(8*m+1-b,a));
    if(h>=lo){
      s.telig+=h-lo+1;
      record(lo,a*lo+b,sw*lo+bw);record(h,a*h+b,sw*h+bw);
      if(h>=ld){s.td+=h-ld+1;record(ld,a*ld+b,sw*ld+bw);}
    }
   }
  }
  cout<<m<<" "<<s.rays<<" "<<s.early<<" "<<s.eelig<<" "<<s.telig<<" "<<s.ed<<" "<<s.td<<endl;
  S.proposals+=s.proposals;S.skipg+=s.skipg;S.skipd+=s.skipd;S.rays+=s.rays;S.early+=s.early;S.eelig+=s.eelig;S.telig+=s.telig;S.ed+=s.ed;S.td+=s.td;S.bad+=s.bad;S.gate=max(S.gate,s.gate);S.ew=min(S.ew,s.ew);S.gW=min(S.gW,s.gW);
 }
 cout<<"total proposals "<<S.proposals<<" gcd skips "<<S.skipg<<" redundancy "<<S.skipd<<" rays "<<S.rays<<" early "<<S.early<<" eligible "<<S.eelig+S.telig<<" deep "<<S.ed+S.td<<" max gate "<<S.gate<<" early W "<<S.ew<<" at gate W "<<S.gW<<" nonpositive "<<S.bad<<" min slope "<<slopeW<<"/"<<slopeC<<endl;
 auto print=[](const char* name,Min x){cout<<name<<" "<<x.m;for(int i=0;i<4;i++)cout<<","<<x.m*x.k*x.d[i]+x.r[i];cout<<" k "<<x.k<<" W "<<x.w<<" c "<<x.c<<endl;};
 print("raw",raw);print("ratio",R);print("deep raw",deepRaw);print("deep ratio",deepRatio);
 assert(S.rays==2952318&&S.eelig+S.telig==553755867&&S.ed+S.td==552454074&&S.bad==0&&S.gate==13&&S.early==1451421&&raw.w==51&&deepRaw.w==90&&R.w==12180&&R.c==42440);
}
