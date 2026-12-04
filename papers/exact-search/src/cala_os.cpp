// Whole-cell signs, enclosed on a dyadic partition of [0,1].
#include "rdzen.hpp"
#include <atomic>
#include <sstream>
using J=std::vector<Ball>;
int NEG,POS,HP,HC,FB,FC;
// On a disk of radius 1/8, use Cauchy for negative indices and the
// integral majorant for positive ones (see METHOD.md).
int cauchy_bits(int low,int high){
    int j=std::max(0,-low-1);
    Z fact;
    mpz_fac_ui(fact.get_mpz_t(),j);
    int neg=32+std::max(0,int(bitlen(fact))-5*j);
    return std::max(neg, std::min(32+8*high,118+2*high));
}
Ball nball(const Ball& a){Ball q;mpfr_neg(q.lo.v,a.hi.v,near);mpfr_neg(q.hi.v,a.lo.v,near);return q;}
Ball error2(int e){return sym(shift(constant(1),e).hi);}
// Use the nearest anchor. delta = (x-center) in exact dyadic arithmetic.
J at(const J& a,int low,int high,long num,int denpow,int degree){
    if(low-degree < -NEG || high>POS)throw std::runtime_error("missing jets");
    J out(high-low+1);if(num==0){for(int s=low;s<=high;s++)out[s-low]=a[s+NEG];return out;}
    Ball step=dyadic(Z(std::abs(num)),8-denpow);const bool minus=num>0;
    std::vector<Ball> weight(degree+1);for(int j=1;j<=degree;j++)weight[j]=divide(step,constant(j));
    // |b_s| <= 2^250 on the disk of radius 1/8 for -166<=s<=60.
    int logdist=int(bitlog(std::abs(num)))-denpow;
    if(logdist>-6)throw std::runtime_error("outside Taylor domain");
    Ball rem=error2(1+cauchy_bits(low,high)+(logdist+3)*(degree+1));
    for(int s=low;s<=high;s++){
        Ball sum=a[NEG+s-degree];
        for(int j=degree;j>=1;j--){Ball term=dotpos(sum,weight[j]);sum=minus?sub(a[NEG+s-j+1],term):add(a[NEG+s-j+1],term);}
        out[s-low]=add(sum,rem);
    }return out;
}
std::vector<J> anchors(const std::string& dir){
    std::vector<J> a(65);
    #pragma omp parallel for schedule(dynamic)
    for(int j=0;j<=64;j++){
        auto der=negative(dyadic(Z(j),-6),NEG-1,256,1600);a[j].assign(der.rbegin(),der.rend());a[j].resize(NEG+POS+1);
    }
    auto origin=load_boxes(dir,0);for(int s=0;s<=POS;s++)a[0][NEG+s]=origin[300+s];
    for(int j=1;j<=64;j++){auto v=at(a[j-1],0,POS,1,6,430);for(int s=0;s<=POS;s++)a[j][NEG+s]=v[s];}
    return a;
}
struct IntBox{Z lo,hi;};
using Row=std::vector<Z>;
std::vector<Row> basis(const std::vector<Ball>&v,int low,int m,int r){
    Vec old(2*r+1),cur(2*r+1),next(2*r+1),po(r+1),pc(r+1),pn(r+1);
    pc[0]=value(1);Real prev=value(1),c;std::vector<Row> rows;
    for(int j=0;j<2*r-1;j++)cur[j]=v[m-1-j-low].lo;
    for(int i=0;i<r;i++){
        if(!mpfr_number_p(cur[i].v)||mpfr_cmp_ui(cur[i].v,0)==0)return {};
        long e=mpfr_get_exp(cur[i].v);long adjust=-(long)std::floor(e/2.);Row row(i+1);
        for(int j=0;j<=i;j++)row[j]=fixed(pc[j],FC+adjust);
        if(row.back()<=0)return {};rows.push_back(std::move(row));if(i+1==r)break;
        Real q=quot(cur[i+1],cur[i]),a;mpfr_add(a.v,q.v,c.v,near);
        Real beta=quot(cur[i],prev);mpfr_neg(c.v,q.v,near);prev=cur[i];
        for(int j=0;j<=i+1;j++){
            pn[j]=j?pc[j-1]:Real();Real tmp;
            if(j<=i){tmp=times(a,pc[j]);mpfr_sub(pn[j].v,pn[j].v,tmp.v,near);}
            if(j<i){tmp=times(beta,po[j]);mpfr_sub(pn[j].v,pn[j].v,tmp.v,near);}
        }po.swap(pc);pc.swap(pn);
        for(int j=i+1;j<=2*r-3-i;j++){
            Real tmp=times(a,cur[j]);mpfr_sub(next[j].v,cur[j+1].v,tmp.v,near);
            if(i){mpfr_mul(tmp.v,beta.v,old[j].v,near);mpfr_sub(next[j].v,next[j].v,tmp.v,near);}
        }old.swap(cur);cur.swap(next);
    }return rows;
}
Z ceil_shift(Z a,long e){if(e>=0)return a<<e;mpz_cdiv_q_2exp(a.get_mpz_t(),a.get_mpz_t(),-e);return a;}
struct Answer{bool pass;int first;};
Answer uniform(const J& v,int low,int r,int m,int radexp){
    auto c=basis(v,low,m,r);if(int(c.size())!=r)return {false,0};
    std::vector<IntBox> b;for(auto &x:v)b.push_back({fixed(x.lo,FB),fixed(x.hi,FB)+1});
    Row diag(r),off(r);std::vector<Z> den(HC+1,1),num(HC+1,1);
    for(int h=1;h<=HC;h++){
        den[h]=den[h-1]*h;num[h]=num[h-1];if(radexp>=8)den[h]<<=(radexp-8);else num[h]<<=(8-radexp);
    }
    int maxs=m-1, maxj=std::max(0,2*r-2-m);
    // On |w-c| <= 1/8, |b_s(w)| <= 2^(24+max(8*maxs,0)) for these entries.
    
    Z tail=ceil_shift(Z(1),FB+1+cauchy_bits(m-2*r+1,maxs)-(radexp-3)*(HC+1));
    for(int i=0;i<r;i++)for(int j=i%2;j<=i;j+=2){
        // Opposite-sign index groups are coupled arbitrarily in a saddle-point matrix.
        Row comb(i+j+1);for(int u=0;u<=i;u++)for(int w=0;w<=j;w++)comb[u+w]+=c[i][u]*c[j][w];
        Z sum=0;for(const Z&x:comb)sum+=abs(x);
        Z radius=sum*tail,left,right;
        for(int h=0;h<=HC;h++){
            Z l=0,u=0;
            for(int w=0;w<=i+j;w++){
                const auto& z=b[m-1-w-h-low]; const Z& a=comb[w];
                mpz_addmul(l.get_mpz_t(),a.get_mpz_t(),(a>=0?z.lo:z.hi).get_mpz_t());
                mpz_addmul(u.get_mpz_t(),a.get_mpz_t(),(a>=0?z.hi:z.lo).get_mpz_t());
            }
            if(h==0){left=l;right=u;}else{
                Z mag=std::max(Z(abs(l)),Z(abs(u)))*num[h];mpz_cdiv_q(mag.get_mpz_t(),mag.get_mpz_t(),den[h].get_mpz_t());radius+=mag;
            }
        }
        if(i==j)diag[i]=(i%2==0?left:-right)-radius;
        else{Z mag=std::max(Z(abs(left)),Z(abs(right)))+radius;off[i]+=mag;off[j]+=mag;}
    }
    for(int i=0;i<r;i++)if(diag[i]<=off[i])return {false,i+1};
    return {true,0};
}
struct Cell {int k,depth;};
