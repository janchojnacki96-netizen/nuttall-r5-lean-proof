#include <cassert>
#include <algorithm>
#include <iostream>
#include <vector>
#include <cstdint>
#ifdef NDEBUG
#error keep assertions enabled
#endif
using Z=long long;
using W=__int128;
constexpr Z U=1LL<<44;
Z checked(W x){assert(-1000*W(U)<x && x<1000*W(U));return Z(x);}
Z down(W x,Z y){assert(y>0);return checked(x/y-(x%y<0));}
Z up(W x,Z y){return -down(-x,y);}
struct I {
 Z a,b;
 I(int v=0):a(v*U),b(v*U){assert(-999<=v&&v<=999);}
 I(Z lo,Z hi):a(checked(lo)),b(checked(hi)){assert(lo<=hi);}
};
I rat(int n,int d){return I(down(W(n)*U,d),up(W(n)*U,d));}
I operator+(I x,I y){return I(x.a+y.a,x.b+y.b);}
I operator-(I x,I y){return I(x.a-y.b,x.b-y.a);}
I operator*(I x,I y){
 W a=W(x.a)*y.a,b=W(x.a)*y.b,c=W(x.b)*y.a,d=W(x.b)*y.b;
 return I(down(std::min({a,b,c,d}),U),up(std::max({a,b,c,d}),U));
}
I operator/(I x,I y){
 assert(y.a>0);
 return I(down(W(x.a)*U,x.a<0?y.a:y.b),up(W(x.b)*U,x.b<0?y.b:y.a));
}
bool operator<(I x,I y){return x.b<y.a;}
I norm(I x){return I(0,std::max(-x.a,x.b));}
using V=std::vector<I>;
I prod(const V&x,const V&y,int k){
 I v;
 for(int j=0;j<=k;j++)v=v+x[j]*y[k-j];
 return v;
}
I sum(const V&x,int f=0){
 I v;
 for(int j=f;j<(int)x.size();j++)v=v+norm(x[j]);
 return v;
}
double show(I x){return double(x.b)/U;}
constexpr int N=48,T=64;
const I R=rat(151,100);
V sine[T+1],cosine[T+1];
void init(){
 for(int i=0;i<=T;i++){
  I y=rat(i,T),c=(1-y*y)/(1+y*y),s=2*y/(1+y*y);
  I a=1,b=0;
  for(int j=0;j<=N;j++){
   sine[i].push_back(b);cosine[i].push_back(a);
   I x=a*c-b*s;b=a*s+b*c;a=x;
  }
 }
}
void chart(I p0,int cell){
 V p(N+1),q(N+1),v(N+1);
 p[0]=p0;v[0]=p0*p0/(1-p0*p0);
 for(int j=0;j<=N;j++){
   q[j]=prod(p,p,j);
   if(j==N)break;
   p[j+1]=R*(q[j]-prod(q,q,j))/(2*(j+1));
   v[j+1]=R*prod(p,v,j)/(j+1);
 }
 I B=rat(105,100),a=R/(N+1),tail=rat(2,100000);
 I pfull=sum(p)+tail,p4=sum(p,N/4)+tail;
 assert(pfull<B);
 // tail of Picard equation by one index >= N/4
 assert(a*(B+2*B*B*B)*p4<tail);
 assert(a*(B+2*B*B*B)<1);
 assert(sum(q,1)+2*B*(sum(p,N/2)+tail) < R*rat(24,100));
 I vt=rat(2,100000);
 I bound=a*((sum(p,N/2)+tail)*(sum(v)+vt)+B*(sum(v,N/2)+vt));
 assert(bound<vt);
 // p, v series in X=x/R. J=int p dx = -w-v+v0.
 V J(N+1);
 for(int n=1;n<=N;n++)J[n]=R*p[n-1]/n;
 I jt=a*(tail+norm(p[N]));
 assert(sum(v)+vt<rat(43,10));
 auto d2=[](const V&c){
    I m;for(int n=1;n<=N;n++)m=m+n*(n*norm(c[n]));
    return m*rat(1,2*T*T);
 };
 auto imag=[](const V&c){
   Z maxw=0;I err;
   for(int n=1;n<=N;n++)err=err+I(0,(c[n].b-c[n].a+1)/2);
   for(int i=0;i<=T;i++){
     W s=0,d=0;
     for(int n=1;n<=N;n++){
        W f=W((c[n].a+c[n].b)/2)*sine[i][n].a;
        if(n%2)s+=f;else d+=f;
     }
     maxw=std::max(maxw,up((s<0?-s:s)+(d<0?-d:d),U));
   }
   return I(0,maxw)+err+sum(c,1)*rat(1,100000);
 };
 I angle=imag(J)+d2(J)+jt;
 assert(angle<rat(118,100));
 I C=cell>=3600?rat(38,100):I(0);
 I minreal=10;
 for(int i=0;i<=T;i++){
    I even=v[0],odd;
    for(int n=1;n<=N;n++){
      if(n%2)odd=odd+cosine[i][n]*v[n];else even=even+cosine[i][n]*v[n];
    }
    I low=even-norm(odd)-d2(v)-vt;
    if(low.a<minreal.a)minreal=low;
 }
 assert(C<minreal);
 I top;
 for(int l=1;l<=401;l++){
    I A=rat(l,500),frac;
    if(l==401){A=rat(4,5);frac=1;}
    else {
       I t=1-A,B1=t-C*t*t/2+C*C*t*t*t/6,E=1;
       for(int n=12;n>0;n--)E=1+B1*E/n;
       E=E+rat(1,1000000000);
       frac=(A*E+rat(21,1000))/rat(102,100);
       if(frac.b<rat(35,100).b)frac=rat(35,100);
       assert(frac<1);
    }
    I pow=1;
    V f(N+1);
    for(int n=1;n<=N;n++){
       pow=pow*frac;
       f[n]=pow*(J[n]+(1-A)*v[n]);
    }
    I bnd=imag(f)+d2(f)+jt+vt;
    if(l<=400)bnd=bnd+rat(1,500)*sum(v,1);
    if(bnd.b>top.b)top=bnd;
 }
 if(cell%50==0||cell==3694)std::cerr<<cell<<" angle "<<show(angle)<<" real "<<double(minreal.a)/U<<" strip "<<show(top)<<" qtail "<<show(sum(q,1))<<std::endl;
 if(!(top<rat(1569,1000)))std::cerr<<"over "<<cell<<" "<<show(top)<<std::endl;
 assert(top<rat(1569,1000));
}
void gain(){
 I worst;
 constexpr int K=36;
 for(int i=0;i<143;i++){
   I s(rat(i,200).a,rat(i+1,200).b),h=s*s,r=R-rat(211,100)*s;
   assert(0<r);
   for(int j=360;j<547;j++){
     I q(rat(j,1000).a,rat(j+1,1000).b);
     I b=rat(24,100)*r,loggain;
     for(int l=0;l<K;l++){
        I t(l*h.a/K,up(W(l+1)*h.b,K)),step=h/K;
        I Q(q.a-(step*rat(1,10)).b,q.b);
        assert(0<Q && Q<rat(6,10));
        I c=Q*(1-Q),den=1-t*Q*Q*(2-Q);
        I rate=c*c/den;
        assert(rate<rat(1,10));
        I a=b,delta,M;
        for(int iter=0;iter<=6;iter++){
          I e=norm(1-2*Q)*a+a*a;
          I f=t*(Q*(4-3*Q)*a+norm(2-3*Q)*a*a+a*a*a);
          M=den-f;assert(rat(7,10)<M);
          delta=(2*c*e+e*e+rate*f)/M;
          I next=b+step*delta;
          if(iter==6)assert(next.b<a.b);
          else a=I(0,next.b+U/1000000);
        }
        loggain=loggain+step*(Q+a)*(Q+a)*(Q+a)/M;
        q=q-step*rate;b=b+step*delta;
     }
     if(loggain.b>worst.b)worst=loggain;
   }
 }
 std::cout<<"log gain <= "<<show(worst)<<std::endl;
 assert(worst<rat(9,100));
 std::cout<<"gain PASS"<<std::endl;
}
int main(){
 init();
 for(int i=0;i<=T;i++)for(auto s:sine[i])assert(I(0,s.b-s.a)<rat(1,100000));
 for(int i=3000;i<3695;i++)chart(I(rat(i,5000).a,rat(i+1,5000).b),i);
 std::cout<<"chart PASS\n";
 gain();
}
