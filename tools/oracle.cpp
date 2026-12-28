// oracle M na nt < f(doubles M^3) : G on a lattice of planes, then local ascent from the best ones; writes planes+G (4 doubles each)
#include <bits/stdc++.h>
#include <omp.h>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
static void binaryIO(){_setmode(_fileno(stdin),_O_BINARY);_setmode(_fileno(stdout),_O_BINARY);} // raw numbers: no Ctrl-Z, no line end translation
#else
static void binaryIO(){}
#endif
using namespace std;static int M;static double h;struct Col{double xi,y;int n;vector<double>z,D,sD,sDz;};static vector<Col>cols;
struct E{double G,t,a,b;};
static E ev(double a,double b,double t){if(b<1e-4)b=1e-4;double N=0,g0=0,ga=0,gb=0;for(const Col&c:cols){double hi0=t-a*c.xi-b*c.y,lo0=hi0-a*h;if(hi0<=0)continue;int k1=lower_bound(c.z.begin(),c.z.end(),lo0)-c.z.begin();if(k1){double d0=c.sD[k1];N+=h*(d0*(hi0-a*h/2)-c.sDz[k1]);g0+=h*d0;ga-=h*d0*(c.xi+h/2);gb-=h*d0*c.y;}
 for(int k=k1;k<c.n&&c.z[k]<hi0;k++){double hi=hi0-c.z[k],l=min(h,hi/a),D=c.D[k];N+=D*hi*l/2;g0+=D*l;ga-=D*l*(c.xi+l/2);gb-=D*l*c.y;}}
 double S=1+a+b;return{S*N/b,S*g0/b,(N+S*ga)/b,(N+S*gb)/b-S*N/b/b};}
int main(int c,char**v){binaryIO();M=atoi(v[1]);int na=atoi(v[2]),nt=atoi(v[3]);h=1.0/M;vector<double>w(size_t(M)*M*M);if(fread(w.data(),8,w.size(),stdin)!=w.size())return 1;
 auto f=[&](int i,int j,int k){return j<0||k<0||j>=M||k>=M?0.:w[(size_t(i)*M+j)*M+k];};
 for(int i=0;i<M;i++)for(int j=0;j<=M;j++){Col q;q.xi=i*h;q.y=j*h;q.sD={0};q.sDz={0};for(int k=0;k<=M;k++){double d=f(i,j,k)-f(i,j,k-1)-f(i,j-1,k)+f(i,j-1,k-1);if(fabs(d)<1e-12)continue;q.z.push_back(k*h);q.D.push_back(d);q.sD.push_back(q.sD.back()+d);q.sDz.push_back(q.sDz.back()+d*k*h);}q.n=q.z.size();if(q.n)cols.push_back(q);}
 struct P{double a,b,t,G;};vector<P>L;mt19937 r(atoi(v[4]));uniform_real_distribution<>u(0,1);double oa=u(r),ob=u(r),ot=u(r);
 for(int i=0;i<=na;i++)for(int j=i;j<=na;j++){double a=min(1.,max(0.,(i+oa-.5)/na)),b=min(1.,max(0.,(j+ob-.5)/na));a=a*(.3+.7*a);b=b*(.3+.7*b);if(i==0)a=0;if(j==na)b=1;if(i==na)a=1;if(a>b)swap(a,b);if(a+b<h)continue;for(int k=0;k<nt;k++)L.push_back({a,b,(k+ot)/nt*(1+a+b)/2,0});}
#pragma omp parallel for schedule(dynamic,32)
 for(size_t i=0;i<L.size();i++)L[i].G=ev(L[i].a,L[i].b,L[i].t).G;
 sort(L.begin(),L.end(),[](const P&x,const P&y){return x.G>y.G;});size_t K=min(L.size(),size_t(atoi(v[5])));
#pragma omp parallel for schedule(dynamic,4)
 for(size_t i=0;i<K;i++){P p=L[i];double st=.5/na;E e=ev(p.a,p.b,p.t);for(int it=0;it<40&&st>1e-5;it++){double n=sqrt(e.t*e.t+e.a*e.a+e.b*e.b)+1e-30;double a=min(1.,max(0.,p.a+st*e.a/n)),b=min(1.,max(0.,p.b+st*e.b/n)),t=min((1+a+b)/2,max(0.,p.t+st*e.t/n));if(a>b)swap(a,b);if(a+b<h){st/=2;continue;}E q=ev(a,b,t);if(q.G>e.G){e=q;p={a,b,t,q.G};st*=1.3;}else st*=.4;}L[i]=p;}
 if(fwrite(L.data(),32,K,stdout)!=K||fflush(stdout))return 1;fprintf(stderr,"planes %zu\n",L.size());}
