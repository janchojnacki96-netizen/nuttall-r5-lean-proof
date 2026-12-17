// Alfa LV: integer enclosures for exp(-exp(t^2)), t >= 0.
// g++ -O3 -std=c++17 -fopenmp moments_lv.cpp -lgmpxx -lgmp -o moments_lv
#include <gmpxx.h>
#include <vector>
#include <iostream>
#include <stdexcept>
using Z = mpz_class;
constexpr int B=6400, N=1530, M=510, SHIFT=14;
const Z S=Z(1)<<B;
struct Iv { Z l,h; };
using Row=std::vector<Iv>;
Z down(const Z &a,const Z &b) { Z x;mpz_fdiv_q(x.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return x; }
Z up(const Z &a,const Z &b) {return -down(-a,b);}
Z power(int a,int b){Z x;mpz_ui_pow_ui(x.get_mpz_t(),a,b);return x;}
Iv exp_pos(const Iv &x){
    if(x.l<0 || x.h>(S<<SHIFT))throw std::runtime_error("range");
    Z l=S,h=S,L=S,H=S;
    for(int j=1;j<=820;++j){
        l=((l*x.l)>>(B+SHIFT))/j;
        h=up(-((-h*x.h)>>(B+SHIFT)),j);
        L+=l;H+=h;
    }
    H+=h;
    for(int j=0;j<SHIFT;++j){
        L=(L*L)>>B;H=-((-H*H)>>B);
    }
    return {L,H};
}
Row block(int i){
    Row a(N),b(N),mom(M),out(M);
    Z x=i*i*(S>>10);
    a[0]=exp_pos({x,x});
    auto e=exp_pos(a[0]);
    b[0]={S*S/e.h,up(S*S,e.l)};
    for(int j=1;j<N;++j){
        Iv prev=(j==1)?Iv{0,0}:a[j-2];
        a[j]={(i*a[j-1].l+prev.l)/(512*j),up(i*a[j-1].h+prev.h,512*j)};
        Z lo=0,hi=0;
        for(int k=1;k<=j;++k){
            const auto &v=b[j-k];
            lo-=(v.h>=0?a[k].h:a[k].l)*(v.h*k);
            hi-=(v.l>=0?a[k].l:a[k].h)*(v.l*k);
        }
        b[j]={down(lo>>B,j),up(-((-hi)>>B),j)};
    }
    for(int k=0;k<M;++k){
        for(int j=k%2;j<N;j+=2){
            mom[k].l+=down(b[j].l*2,j+k+1);
            mom[k].h+=up(b[j].h*2,j+k+1);
        }
    }
    for(int p=0;p<M;++p){
        Z v=1,lo=0,hi=0;
        for(int k=p;k>=0;--k){
            lo+=v*mom[k].l;hi+=v*mom[k].h;
            v=(v*i*k)/(p-k+1);
        }
        Z den=32*power(96,p);
        out[p]={down(lo,den),up(hi,den)};
    }
    return out;
}
int main(){
    std::vector<Row> rows(48);
    #pragma omp parallel for num_threads(6) schedule(dynamic)
    for(int k=0;k<48;++k)rows[k]=block(1+2*k);
    auto e9=exp_pos({9*S,9*S});
    if(e9.l<5000*S||exp_pos({5000*S,5000*S}).l<=S*S)return 2;
    Z err=up(7*S,2*power(7,N));
    std::cout<<B<<" "<<N<<" "<<M<<"\n";
    for(int p=0;p<M;++p){
        Z lo=-err,hi=err+1;
        for(auto &row:rows){lo+=row[p].l;hi+=row[p].h;}
        if(lo<=0||hi<lo)return 3;
        std::cout<<lo<<" "<<hi<<"\n";
    }
}
