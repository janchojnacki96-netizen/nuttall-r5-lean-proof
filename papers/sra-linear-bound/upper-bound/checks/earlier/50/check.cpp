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
constexpr int N=48,T=1200;
const I R=rat(148,100);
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
 V p(N+1),q(N+1),v(N+1),w(N+1);
 p[0]=p0;v[0]=p0*p0/(1-p0*p0);
 for(int j=0;j<=N;j++){
   q[j]=prod(p,p,j);
   if(j==N)break;
   p[j+1]=R*(q[j]-prod(q,q,j))/(2*(j+1));
   v[j+1]=R*prod(p,v,j)/(j+1);
   w[j+1]=0-v[j+1]-R*p[j]/(j+1);
 }
 I B=rat(85,100),a=R/(N+1),tail=rat(1,100000);
 I pfull=sum(p)+tail,p4=sum(p,N/4)+tail;
 assert(pfull<B);
 // tail of Picard equation by one index >= N/4
 assert(a*(B+2*B*B*B)*p4<tail);
 assert(a*(B+2*B*B*B)<1);
 assert(sum(q,1)+2*B*(sum(p,N/2)+tail) < R*rat(21,100));
 I vt=rat(1,100000);
 I bound=a*((sum(p,N/2)+tail)*(sum(v)+vt)+B*(sum(v,N/2)+vt));
 assert(bound<vt);
 I wt=vt+a*(tail+norm(p[N]));
 I L;
 for(int n=1;n<=N;n++)L=L+n*norm(w[n]);
 // B=p0/p=1-p0*R*int(1-q)/2, require Re(B^4-p0^2 B^2)>0.
 V b(N+1);b[0]=1;
 for(int j=0;j<N;j++)b[j+1]=R*p0*(q[j]-(j==0?1:0))/(2*(j+1));
 I bt=R*p0*(norm(q[N])+2*B*(sum(p,N/2)+tail))/(2*(N+1));
 I M=sum(b)+bt;
 assert(M<rat(15,10));
 I bn;for(int j=1;j<=N;j++)bn=bn+j*norm(b[j]);
 I fudge=(4*M*M*M+2*p0*p0*M)*(bt+bn*rat(1,T));
 I maxval;
 for(int i=0;i<=T;i++){
   I s,d;
   for(int n=1;n<=N;n+=2)s=s+sine[i][n]*w[n];
   for(int n=2;n<=N;n+=2)d=d+sine[i][n]*w[n];
   I val=norm(s)+norm(d);
   I ec,oc;
   for(int n=0;n<=N;n+=2)ec=ec+cosine[i][n]*b[n];
   for(int n=1;n<=N;n+=2)oc=oc+cosine[i][n]*b[n];
   for(int sign:{-1,1}){
     I re=ec+sign*oc,im;
     for(int n=1;n<=N;n++)im=im+(n%2?sign:1)*sine[i][n]*b[n];
     I a2=re*re-im*im,b2=2*re*im;
     I y=a2*a2-b2*b2-p0*p0*a2;
     assert(fudge<y);
   }
   if(val.b>maxval.b)maxval=val;
 }
 I chk=maxval+L*rat(1,T)+wt;
 if(cell%100==0||cell==601)std::cerr<<cell<<" "<<show(sum(p))<<" "<<show(sum(q,1))<<" "<<show(chk)<<" "<<show(p4)<<" "<<show(bound)<<std::endl;
 assert(chk<rat(1569,1000));
}
void gain(){
 // t=sqrt(h), q0=p0^2. Slightly larger domains for analytic margins.
 I maximum;
 for(int i=0;i<715;i++){
   I s(rat(i,1000).a,rat(i+1,1000).b);
   I h=s*s,r=R-rat(206,100)*s;
   assert(0<r);
   for(int j=0;j<363;j++){
     I q(rat(j,1000).a,rat(j+1,1000).b);
     I b=rat(21,100)*r,d=b,dd,den;
     for(int l=0;l<=12;l++){
        dd=(q+d)*(q+d);
        den=1-h*dd*(2-q+d);
        assert(rat(7,10)<den);
        I next=b+h*dd*(1-q+d)*(1-q+d)/den;
        if(l==12)assert(next.b<d.b);
        else d=I(0,next.b+U/100000);
     }
     I g=h*(q+d)*dd/den;
     if(g.b>maximum.b)maximum=g;
     assert(g<rat(46,1000));
   }
 }
 std::cout<<"log gain <= "<<show(maximum)<<" PASS\n";
}
int main(){
 init();
 gain();
 for(int i=0;i<602;i++)chart(I(rat(i,1000).a,rat(i+1,1000).b),i);
 std::cout<<"chart PASS\n";
}
