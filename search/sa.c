/* sa.c -- simulated annealing for C4-free graphs on N vertices with min degree >= s.
 * Energy = A * sum_{pairs} C(codeg,2) + B * sum_v max(0, s-deg v).
 * Start: polarity graph ER_q (q <= 16 a prime power) minus random vertices (mode 1) or empty graph (mode 0).
 * Usage: sa N s q mode seed seconds T0 T1 [L]
 * (L = moves per run; the temperature goes geometrically from T0 to T1) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <time.h>
#define M 200
static int N,s,q; static uint8_t a[M][M]; static int cn[M][M],dg[M],nb[M][M],pos[M][M];
static uint64_t r; static inline uint64_t rn(void){r^=r<<13;r^=r>>7;r^=r<<17;return r;}
static inline double u01(void){return (rn()>>11)*(1.0/9007199254740992.0);}
static const double A=1.0,B=1.0;
static void flip(int x,int y){ int add=!a[x][y];
  if(add){ for(int i=0;i<dg[x];i++){int z=nb[x][i];cn[y][z]++;cn[z][y]++;} for(int i=0;i<dg[y];i++){int z=nb[y][i];cn[x][z]++;cn[z][x]++;}
    a[x][y]=a[y][x]=1;pos[x][y]=dg[x];nb[x][dg[x]++]=y;pos[y][x]=dg[y];nb[y][dg[y]++]=x; }
  else { a[x][y]=a[y][x]=0; int p=pos[x][y],l=nb[x][--dg[x]];nb[x][p]=l;pos[x][l]=p; p=pos[y][x];l=nb[y][--dg[y]];nb[y][p]=l;pos[y][l]=p;
    for(int i=0;i<dg[x];i++){int z=nb[x][i];cn[y][z]--;cn[z][y]--;} for(int i=0;i<dg[y];i++){int z=nb[y][i];cn[x][z]--;cn[z][x]--;} } }
static double dadd(int x,int y){ int c=0; for(int i=0;i<dg[x];i++)c+=cn[y][nb[x][i]]; for(int i=0;i<dg[y];i++)c+=cn[x][nb[y][i]]; return A*c-B*((dg[x]<s)+(dg[y]<s)); }
static double ddel(int x,int y){ int c=0; for(int i=0;i<dg[x];i++){int z=nb[x][i];if(z!=y)c+=cn[y][z]-1;} for(int i=0;i<dg[y];i++){int z=nb[y][i];if(z!=x)c+=cn[x][z]-1;} return -A*c+B*((dg[x]<=s)+(dg[y]<=s)); }
static double energy(void){double e=0;for(int i=0;i<N;i++){if(dg[i]<s)e+=B*(s-dg[i]);for(int j=0;j<i;j++)e+=A*cn[i][j]*(cn[i][j]-1)/2;}return e;}
static int fa[16][16], fm[16][16];
static void field(void){ int p=q,e=1; if(q==8){p=2;e=3;} else if(q==9){p=3;e=2;} else if(q==4){p=2;e=2;} else if(q==16){p=2;e=4;}
  /* monic reduction polynomials: 4: x^2+x+1, 8: x^3+x+1, 9: x^2+1, 16: x^4+x+1 (low coefficients) */
  int red[4]={0}; if(q==4){red[0]=1;red[1]=1;} if(q==8){red[0]=1;red[1]=1;} if(q==9){red[0]=1;} if(q==16){red[0]=1;red[1]=1;}
  for(int a=0;a<q;a++)for(int b=0;b<q;b++){ int A1[4],B1[4],P[8]={0},t=a,u=b; for(int i=0;i<e;i++){A1[i]=t%p;t/=p;B1[i]=u%p;u/=p;}
    int v=0,w=1; for(int i=0;i<e;i++){v+=((A1[i]+B1[i])%p)*w;w*=p;} fa[a][b]=v;
    for(int i=0;i<e;i++)for(int j=0;j<e;j++)P[i+j]=(P[i+j]+A1[i]*B1[j])%p; for(int d=2*e-2;d>=e;d--){int c=P[d];P[d]=0;for(int i=0;i<e;i++)P[d-e+i]=(P[d-e+i]+(p-red[i])%p*c)%p;}
    v=0;w=1;for(int i=0;i<e;i++){v+=P[i]*w;w*=p;} fm[a][b]=v; } }
static void init(int mode){ memset(a,0,sizeof a);memset(cn,0,sizeof cn);memset(dg,0,sizeof dg); if(!mode)return; int P[M*2][3],n=0; for(int i=0;i<q;i++)for(int j=0;j<q;j++){P[n][0]=1;P[n][1]=i;P[n++][2]=j;} for(int j=0;j<q;j++){P[n][0]=0;P[n][1]=1;P[n++][2]=j;} P[n][0]=P[n][1]=0;P[n++][2]=1;
  int id[M*2];for(int i=0;i<n;i++)id[i]=i;for(int i=n-1;i>0;i--){int j=rn()%(i+1),t=id[i];id[i]=id[j];id[j]=t;} int m=n<N?n:N; for(int i=0;i<m;i++)for(int j=0;j<i;j++){int*x=P[id[i]],*y=P[id[j]];if(fa[fa[fm[x[0]][y[0]]][fm[x[1]][y[1]]]][fm[x[2]][y[2]]]==0)flip(i,j);} }
int main(int c,char**v){ N=atoi(v[1]);s=atoi(v[2]);q=atoi(v[3]);int mode=atoi(v[4]);r=atoll(v[5])*0x9E3779B97F4A7C15ULL+1234567;double sec=atof(v[6]),T0=atof(v[7]),T1=atof(v[8]);time_t t0=time(0);field();double best=1e9;long runs=0; const long L=c>9?atol(v[9]):60000000;
  while(time(0)-t0<sec){ init(mode);runs++;double e=energy(),lb=e; for(long it=0;it<L;it++){ double T=T0*pow(T1/T0,(double)it/L); if(!(it&0xFFFF)&&time(0)-t0>=sec)break; int x=rn()%N; double d; 
      if(rn()&1){ int y=rn()%N; if(x==y)continue; d=a[x][y]?ddel(x,y):dadd(x,y); if(d<=0||u01()<exp(-d/T)){flip(x,y);e+=d;} }
      else { if(!dg[x])continue; int y=nb[x][rn()%dg[x]],z=rn()%N; if(z==x||a[x][z])continue; d=ddel(x,y); flip(x,y); double d2=dadd(x,z); if(d+d2<=0||u01()<exp(-(d+d2)/T)){flip(x,z);e+=d+d2;} else flip(x,y); }
      if(e<lb)lb=e; if(e<0.5&&energy()<0.5){ printf("SOLUTION 1:");for(int i=0;i<N;i++)for(int j=0;j<i;j++)if(a[i][j])printf(" %d-%d",j,i);printf("\n");fprintf(stderr,"N=%d s=%d found run=%ld t=%lds\n",N,s,runs,(long)(time(0)-t0));return 0;} }
    if(lb<best)best=lb; }
  fprintf(stderr,"N=%d s=%d mode=%d runs=%ld best=%.0f\n",N,s,mode,runs,best); return 1; }
