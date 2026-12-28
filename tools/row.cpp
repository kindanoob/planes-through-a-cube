// rows: for planes (a,b,t) read from stdin (doubles), write class-integrals (1+a+b)*area per class
#include <bits/stdc++.h>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
static void binaryIO(){_setmode(_fileno(stdin),_O_BINARY);_setmode(_fileno(stdout),_O_BINARY);} // raw numbers: no Ctrl-Z, no line end translation
#else
static void binaryIO(){}
#endif
using namespace std;
int main(int c,char**v){binaryIO();int M=atoi(v[1]);double h=1.0/M;int H=(M+1)/2;map<array<int,3>,int> id;vector<int> cl(M*M*M);
 for(int i=0;i<H;i++)for(int j=i;j<H;j++)for(int k=j;k<H;k++){int n=id.size();id[{i,j,k}]=n;}
 for(int i=0;i<M;i++)for(int j=0;j<M;j++)for(int k=0;k<M;k++){array<int,3>q{min(i,M-1-i),min(j,M-1-j),min(k,M-1-k)};sort(q.begin(),q.end());cl[(i*M+j)*M+k]=id[q];}
 int nc=id.size();vector<double> P;double b[3];while(fread(b,8,3,stdin)==3)P.insert(P.end(),b,b+3);size_t N=P.size()/3;vector<double> R(N*nc);
#pragma omp parallel for schedule(dynamic,64)
 for(size_t p=0;p<N;p++){double a=max(fabs(P[3*p]),1e-4),B=max(fabs(P[3*p+1]),1e-4),t=P[3*p+2];if(a>B)swap(a,B);double*r=&R[p*nc];double f=1+a+B;
  auto A=[&](double u){if(u<=0)return 0.;double F=(a+B)*h;if(u>=F)return h*h;if(u>F/2){u=F-u;return h*h-(u<=a*h?u*u/(2*a*B):h*(u-a*h/2)/B);}return u<=a*h?u*u/(2*a*B):h*(u-a*h/2)/B;};
  for(int i=0;i<M;i++)for(int j=0;j<M;j++){double u=t-a*i*h-B*j*h;int k1=min(M-1,(int)floor(u/h)),k0=max(0,(int)floor((u-(a+B)*h)/h)-1);if(u<=0)continue;double pr=A(u-k0*h);for(int k=k0;k<=k1;k++){double q=A(u-(k+1)*h);r[cl[(i*M+j)*M+k]]+=(pr-q)*f;pr=q;}}}
 return fwrite(R.data(),8,R.size(),stdout)==R.size()&&!fflush(stdout)?0:1;}
