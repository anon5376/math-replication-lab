#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <limits>
#include <vector>

struct Totals { long long triples=0, enough=0, cores=0, cutoffs=0; int minimum=1000000, max_residues=0; };
int count_words(int H,int a,int b,int d) {
    int n=0;
    for(int x=0;x*a<=H;++x)
        for(int y=0;x*a+y*b<=H;++y)
            n+=(H-x*a-y*b)/d+1;
    return n;
}
int main(){
    assert(5*(31*31-1) < 6*31*(31-5));
    std::array<long long,4> total{};
    int best=1000000, bigBest=1000000;
    std::cout<<"m,triple_gate,primitive_residue_gate,eligible_cores,eligible_cutoffs,min_W,max_upper_band_residues\n";
    for(int m=16;m<=85;++m){
        const int C=(5*(m*m-1)-1)/(m-5), H=C+m-1;
        Totals s;
        // Independent global generator ceiling, not the nesting of the Apéry checker.
        int dmax=m+2;
        for(int d=m+3;d<C;++d){
            if(count_words(H,m+1,m+2,d)<m-1)break;
            dmax=d;
        }
        std::vector<unsigned char> member(H+1);
        std::vector<int> prefix(H+2);
        for(int d=m+3;d<=dmax;++d){
            for(int a=m+1;a+1<d;++a){
                for(int b=a+1;b<d;++b){
                    if(count_words(H,a,b,d)<m-1)continue;
                    ++s.triples;
                    if(m>=70){
                        // Separate degree-six residue traversal (no membership or cutoff logic).
                        std::vector<unsigned char> residues(m);
                        for(int x=0;x<=6;++x)for(int y=0;x+y<=6;++y)
                            for(int z=0;x+y+z<=6;++z){
                                int q=x*a+y*b+z*d;
                                if(q<=H)residues[q%m]=1;
                            }
                        const int k=std::count(residues.cbegin(),residues.cend(),1);
                        s.max_residues=std::max(s.max_residues,k);
                    }
                    member[0]=1;
                    for(int n=1;n<=H;++n)
                        member[n]=(n>=m&&member[n-m])||(n>=a&&member[n-a])||
                                  (n>=b&&member[n-b])||(n>=d&&member[n-d]);
                    if(member[a-m]||member[b-m]||member[b-a]||
                       member[d-m]||member[d-a]||member[d-b])continue;
                    prefix[0]=0;
                    for(int n=0;n<=H;++n)prefix[n+1]=prefix[n]+member[n];
                    if(prefix[H+1]-prefix[H+1-m]<m-1)continue;
                    ++s.enough;
                    bool eligible=false;
                    for(int c=d+1;c<=C;++c){
                        if(member[c-1]||prefix[c+m]-prefix[c]!=m-1)continue;
                        eligible=true;++s.cutoffs;
                        const int W=5*prefix[c]-c;
                        assert(W>=0);
                        s.minimum=std::min(s.minimum,W);
                    }
                    if(eligible)++s.cores;
                }
            }
        }
        if(m>=70)assert(s.max_residues<m-1);
        total[0]+=s.triples;total[1]+=s.enough;total[2]+=s.cores;total[3]+=s.cutoffs;
        best=std::min(best,s.minimum);
        if(m>=31)bigBest=std::min(bigBest,s.minimum);
        std::cout<<m<<","<<s.triples<<","<<s.enough<<","<<s.cores<<","<<s.cutoffs<<",";
        if(s.cutoffs)std::cout<<s.minimum;
        std::cout<<","<<s.max_residues<<"\n";
    }
    assert((total==std::array<long long,4>{430073,43850,43318,54228}));
    assert(best==19&&bigBest==88);
    std::cerr<<"PASS: 430073 gated triples, 43850 primitive residue cores, 43318 eligible cores, 54228 eligible cutoffs, minimum 19 (88 for m>=31)\n";
}
