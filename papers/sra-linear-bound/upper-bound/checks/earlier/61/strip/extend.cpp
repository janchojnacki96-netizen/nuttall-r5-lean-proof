#include <cstdlib>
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
constexpr Z U=1LL<<48;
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
constexpr int N=56,T=64;
const I R=rat(1521,1000);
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
 I B=rat(111,100),a=R/(N+1),tail=rat(2,100000);
 I pfull=sum(p)+tail,p4=sum(p,N/4)+tail;
 assert(pfull<B);
 // tail of Picard equation by one index >= N/4
 assert(a*(B+2*B*B*B)*p4<tail);
 assert(a*(B+2*B*B*B)<1);
 assert(sum(q,1)+2*B*(sum(p,N/2)+tail) < R*rat(249,1000));
 I vt=rat(2,100000);
 I bound=a*((sum(p,N/2)+tail)*(sum(v)+vt)+B*(sum(v,N/2)+vt));
 assert(bound<vt);
 // p, v series in X=x/R. J=int p dx = -w-v+v0.
 V J(N+1);
 for(int n=1;n<=N;n++)J[n]=R*p[n-1]/n;
 I jt=a*(tail+norm(p[N]));
 assert(sum(v)+vt<rat(15,1));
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
 assert(angle<rat(140,100));
 I C=rat(34,100);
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
 I top,loss(-50);
 auto test=[&](I A,I L0,I s,int l){
   I d=1-A;
   I r=rat(1,1000)+s*(rat(1558,1000)-s*s*(rat(34,1000)+s*s*rat(4,1000)));
   I frac=r/R, L=L0*r; // L is coefficient of X
   I pow=1;
   V f(N+1),Vv(N+1),P(N+1);
   Vv[0]=v[0];P[0]=r*p[0];
   for(int n=1;n<=N;n++){
      pow=pow*frac;
      Vv[n]=pow*v[n];P[n]=pow*r*p[n];
      f[n]=pow*J[n]+d*(Vv[n]-A*L*Vv[n-1]);
   }
   I bnd=imag(f)+d2(f)+jt+d*(vt+A*L*(vt+norm(Vv[N])));
   if(bnd.b>top.b)top=bnd;
   // C=Vv*(1-A L X), C'=Vv*M, P=Vv'/Vv
   constexpr int K0=28;
   V C(K0+1),M(K0+1),E(K0+1),Zt(K0+1),G(K0+1);
   C[0]=Vv[0];M[0]=P[0]-A*L;
   for(int n=1;n<=K0;n++){
     C[n]=Vv[n]-A*L*Vv[n-1];M[n]=P[n]-A*L*P[n-1];
   }
   I dv=d*Vv[0];assert(dv<rat(34,10));
   I g=1;
   for(int j=25;j>=3;j--)g=1-dv*g/j;
   I err=rat(1,1000000000);
   g=g/2+I(-err.b,err.b);
   Zt[0]=Vv[0]*g;E[0]=Vv[0]*(1-dv*g);
   I logpow=L*L;
   for(int n=1;n<=K0;n++){
     I sum1;
     for(int j=1;j<=n;j++)sum1=sum1+(j*C[j])*E[n-j];
     E[n]=C[n]-d*sum1/n;
     Zt[n]=(prod(M,E,n-1)-prod(P,Zt,n-1))/n;
     G[n]=(n==1?L:((n%2==0?0-logpow:logpow)/n))-Zt[n];
     if(n>=2)logpow=logpow*d*L;
   }
   // upper bounds for the tails after K0
   I tv=sum(Vv,K0+1)+vt, tp=sum(P,K0+1)+r*tail;
   I tc=tv+A*L*(norm(Vv[K0])+tv), tm=tp+A*L*(norm(P[K0])+tp);
   I kc,ke,ee,et,pp;
   for(int j=1;j<=K0;j++){
      kc=kc+j*norm(C[j]);
      ke=ke+norm(E[K0+1-j]);
      ee=ee+j*norm(C[j])*ke;
      et=et+norm(M[j])*(ke+norm(E[K0-j]));
      pp=pp+norm(P[j])*(sum(Zt,K0-j));
   }
   I te=(tc*(1+d*sum(E))+d*ee/(K0+1))/(1-d*(tc+kc/(K0+1)));
   I tz=(tm*sum(E)+(sum(M)+tm)*te+tp*sum(Zt)+et+pp+norm(M[0])*norm(E[K0])+norm(P[0])*norm(Zt[K0]))/(K0+1-sum(P)-r*tail);
   I tl=logpow/(K0+1)/(1-d*L);
   I u=1-s; I F;
   for(int j=140;j>=3;j--)F=(F+rat(1,j))*u;
   F=rat(10002,10000)*u*u*(1+F+rat(1,1000000));
   I D;
   for(int j=202;j>=2;j--)D=rat(1,j)+d*D;
   I row=F/(d*d)-D-Zt[0]+sum(G,1)+tz+tl;
   if(!(row<rat(-1,500))){
      I peak(-100);
      for(int i=0;i<=T;i++){
        I even,odd;
        for(int j=1;j<=K0;j++){
          if(j%2)odd=odd+cosine[i][j]*G[j];else even=even+cosine[i][j]*G[j];
        }
        I hi=even+norm(odd);
        if(hi.b>peak.b)peak=hi;
      }
      G.resize(N+1);
      row=F/(d*d)-D-Zt[0]+peak+d2(G)+tz+tl;
   }
   if(row.b>loss.b)loss=row;
   if(!(row<rat(-1,500))||!(bnd<rat(1569,1000))){
      if(l<0)std::cerr<<"over "<<cell<<" l "<<l<<" s "<<show(s)<<" a "<<show(A)<<" strip "<<show(bnd)<<" loss "<<show(row)<<" tz "<<show(tz)<<" te "<<show(te)<<" tl "<<show(tl)<<" gain "<<show(F/(d*d))<<"\n";
      return false;
   }
   return true;
 };
 constexpr int divi=500;
 int tick=1000;
 for(int l=divi*98/100;l>=1;l--){
   I A(rat(l-1,divi).a,rat(l,divi).b);
   for(;;tick--){
     I top0=top,loss0=loss;
     if(test(A,rat(38,100),rat(tick,1000),l))break;
     top=top0;loss=loss0;
     if(tick<=101){
       std::cerr<<"gap at "<<cell<<" l "<<l<<"\n";std::abort();
     }
   }
 }
 for(int l=1;l<=38;l++)if(!test(rat(98,100),I(rat(l-1,100).a,rat(l,100).b),1,-l))std::abort();
 if(cell%10==0||cell==4388)std::cerr<<cell<<" qnorm "<<show((sum(q,1)+2*B*(sum(p,N/2)+tail))/R)<<" angle "<<show(angle)<<" real "<<double(minreal.a)/U<<" strip "<<show(top)<<" loss "<<show(loss)<<std::endl;
}
void gain(){
 I worst;
 constexpr int K=48;
 for(int i=0;i<1415;i++){
   I s(rat(i,2000).a,rat(i+1,2000).b),h=s*s;
   I lambda=rat(2025,1000)+rat(95,100)*h-rat(72,100)*h*h;
   I r=R-s*(rat(2025,1000)+rat(95,300)*h-rat(72,500)*h*h);
   if(r.a<=0)r=I(0,r.b);
   for(int j=715;j<771;j++){
     I q(rat(j,1000).a,rat(j+1,1000).b);
     I b=rat(249,1000)*r,loggain;
     for(int l=0;l<K;l++){
        I t(l*h.a/K,up(W(l+1)*h.b,K)),step=h/K;
        I Q(q.a-(step*rat(1,10)).b,q.b);
        assert(0<Q && Q<rat(79,100));
        I c=Q*(1-Q),den=1-t*Q*Q*(2-Q);
        I rate=c*c/den;
        assert(rate<rat(1,10));
        I a=b,delta,M;
        for(int iter=0;iter<=6;iter++){
          I e=norm(1-2*Q)*a+a*a;
          I f=t*(Q*(4-3*Q)*a+norm(2-3*Q)*a*a+a*a*a);
          M=den-f;assert(rat(56,100)<M);
          delta=(2*c*e+e*e+rate*f)/M;
          I next=b+step*delta;
          if(iter==6)assert(next.b<a.b);
          else a=I(0,next.b+U/1000000);
        }
        loggain=loggain+step*(Q+a)*(Q+a)*(Q+a)/M;
        q=q-step*rate;b=b+step*delta;
     }
     assert(loggain<rat(39,100));
     I bound=1;
     for(int l=10;l>=1;l--)bound=1+bound*loggain/l;
     I cost=4*(bound+rat(1,100000000))/(lambda*lambda);
     if(cost.b>worst.b)worst=cost;
   }
 }
 std::cout<<"cost <= "<<show(worst)<<std::endl;
 assert(worst<rat(997,1000));
 std::cout<<"gain PASS"<<std::endl;
}
int main(){
 init();
 for(int i=0;i<=T;i++)for(auto s:sine[i])assert(I(0,s.b-s.a)<rat(1,100000));
 for(int i=4230;i<=4388;i+=1)chart(I(rat(i,5000).a,rat(i+1,5000).b),i);
 std::cout<<"chart PASS"<<std::endl;
 
 gain();
}
