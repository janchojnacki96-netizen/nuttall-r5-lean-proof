#include "cala_os.cpp"
#include <fstream>

int main(int argc,char**argv) try {
    if(argc!=5) return 2;
    int r=std::stoi(argv[1]), m=std::stoi(argv[2]), depth=std::stoi(argv[3]);
    if(r<2 || r>10000 || m<1 || m>2*r || depth<7 || depth>20)return 2;
    // Keep the small-rank working precision, then increase with rank.
    FB=std::max(1050,24*r); FC=std::max(240,5*r);
    HP=std::max(260,FB/4); HC=std::max(78,FC/4);
    POS=m-1;
    int low=m-2*r+1-HC;
    int transfer=std::max(430,(FB+cauchy_bits(0,POS)+120)/3);
    NEG=std::max(transfer,HP-low)+2;
    precision=std::max(1728,FB+640);
    // For small ranks use the validated [0,3/4] tail and t=2 anchor.
    int end=r<=61?48:(r<=144?64:(r<=9000?128:192));
    int last=r<=144?128:256;
    std::vector<J> a(last+1);
    #pragma omp parallel for schedule(dynamic)
    for(int j=0;j<=last;j++){
        auto jet=negative(dyadic(Z(j),-6),NEG-1,256,precision-128);
        a[j].assign(jet.rbegin(),jet.rend());a[j].resize(NEG+POS+1);
    }
    for(int s=0;s<=POS;s++)a[last][NEG+s]=error2(last==128?-6000:-1000000);
    for(int j=last-1;j>=0;j--){
        auto b=at(a[j+1],0,POS,-1,6,transfer);
        for(int s=0;s<=POS;s++)a[j][NEG+s]=b[s];
    }
    std::ofstream report(argv[4]);
    if(!report)throw std::runtime_error("cannot write certificate");
    std::vector<Cell> active;
    for(int j=0;j<end;j++)active.push_back({j,6});
    for(int level=6;!active.empty();level++){
        std::vector<Cell> next;std::atomic<bool> bad(false),open(false);
        #pragma omp parallel for schedule(dynamic)
        for(int n=0;n<int(active.size());n++){
            if(bad.load())continue;
            Cell c=active[n];int d=c.depth+1,t=2*c.k+1,j=(t+(1<<(d-7)))>>(d-6);
            auto b=at(a[j],low,POS,t-(long(j)<<(d-6)),d,HP);
            Vec mid;for(auto &v:b)mid.push_back(v.lo);
            if(first_fail(m,r,mid,low)>0){
                int p=residual(m,r,b,low,FB-50);
                if(p>0){
                    #pragma omp critical
                    {if(!bad.exchange(true))report<<"negative,"<<p<<','<<t<<','<<d<<'\n';}
                    continue;
                }
            }
            bool ok=uniform(b,low,r,m,d).pass;
            #pragma omp critical
            {
                if(ok)report<<"cell,"<<c.k<<','<<c.depth<<'\n';
                else if(level==depth)open=true;
                else{next.push_back({2*c.k,level+1});next.push_back({2*c.k+1,level+1});}
            }
        }
        if(bad){std::cout<<"negative\n";return 0;}
        if(open){std::cout<<"unresolved\n";return 0;}
        active.swap(next);
    }
    std::cout<<"positive\n";return 0;
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 2;}
