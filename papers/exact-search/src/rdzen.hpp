#define main upstream_main
#include "certificate.cpp"
#undef main
#include <climits>
#include <stdexcept>
// All b_s at one of the two published real anchors, L = 256.
std::vector<Ball> load_boxes(const std::string& dir,int anchor){
    if(anchor!=0 && anchor!=15)throw std::invalid_argument("unknown anchor");
    int b=anchor==0?8500:9000;
    const auto path=dir+(anchor==0?"/cache_500_0_1_65536_256_8500_1000_300":"/cache_500_15_8192_131072_256_9000_1000_300");
    FILE* f=fopen(path.c_str(),"rb");if(!f)throw std::runtime_error("missing cache");
    std::vector<Ball> vals;
    for(int s=-300;s<=999;s++){
        Z x,y;if(!mpz_inp_raw(x.get_mpz_t(),f)||!mpz_inp_raw(y.get_mpz_t(),f)||x>y)throw std::runtime_error("corrupt input");
        vals.push_back({dyadic(x,-b-512).lo,dyadic(y,-b-512).hi});
    }
    if(fgetc(f)!=EOF)throw std::runtime_error("unexpected data");fclose(f);return vals;
}
// Expand scaled cumulants around the published anchor. The result encloses the value
// at any single dyadic t in the indicated range. Derivative data are recomputed there.
std::vector<Ball> samples(const std::vector<Ball>& anchor,int anchor_num,int num,int den,int low,int high,int bits){
    if(low < -300 || high>999 || num<0 || den<1 || num>den/8 || (den&(den-1)))throw std::invalid_argument("outside design range");
    long diff=long(num)*8192-long(anchor_num)*den; long q=8192L*den;
    if(diff==0)return {anchor.begin()+low+300,anchor.begin()+high+301};
    Ball dx=divide(constant(std::abs(diff)),constant(q));
    Ball t=divide(constant(num),constant(den));
    std::vector<Ball> v;
    if(low<0){auto neg=negative(t,-low-1,256,bits);v.insert(v.end(),neg.rbegin(),neg.rend());}
    // b'_s = -L b_(s-1); integrate the Taylor polynomial of Phi through degree 299.
    std::vector<Ball> weights(high+301);weights[0]=constant(1);
    for(int j=1;j<=high+300;j++)weights[j]=divide(mul(weights[j-1],scale(dx,256)),constant(j));
    Ball power=constant(1),factor=scale(dx,4);
    for(int j=0;j<300;j++)power=mul(power,factor);
    Ball tail=mul(shift(constant(1),22),mul(power,dx)); // bounds Phi rest integrated once
    for(int s=0;s<=high;s++){
        Ball sum;for(int j=0;j<=s+300;j++){
            const Ball& x=anchor[300+s-j];const Ball& w=weights[j];Ball term=dotpos(x,w);
            sum=(diff>0 && (j&1))?sub(sum,term):add(sum,term);
        }
        v.push_back(add(sum,sym(tail.hi)));
        tail=divide(mul(tail,scale(dx,256)),constant(s+2));
    }return v;
}
// A sweep of the adjacent determinants on one axis, exploratory only.
void survey(const std::vector<Ball>& vals,int low,int high,int lo,int hi,int maxrank){
    Vec prev(vals.size()+2,value(1)),cur,next(vals.size());std::vector<int> bad(hi-lo+1,0);
    for(const auto& b:vals)cur.push_back(b.lo);
    for(int p=1;p<=maxrank;p++){
        int n=vals.size()-2*(p-1);for(int m=std::max(lo,low+2*p-1);m<=hi;m++){
            int j=m-2*p+1-low;
            if(!bad[m-lo] && (!mpfr_number_p(cur[j].v)||mpfr_cmp_ui(cur[j].v,0)<=0))bad[m-lo]=p;
        }
        if(p==maxrank)break;
        for(int j=0;j<n-2;j++){
            Real a,b;mpfr_mul(a.v,cur[j+1].v,cur[j+1].v,near);mpfr_mul(b.v,cur[j].v,cur[j+2].v,near);
            mpfr_sub(a.v,a.v,b.v,near);mpfr_div(next[j].v,a.v,prev[j+2].v,near);
        }
        prev.swap(cur);cur.swap(next);
    }
    for(int m=lo;m<=hi;m++)std::cout<<m<<','<<bad[m-lo]<<'\n';
}
