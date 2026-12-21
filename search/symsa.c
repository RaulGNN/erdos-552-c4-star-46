/* symsa.c -- annealing over C4-free graphs invariant under an automorphism of prime order p.
 * Moves flip whole edge orbits.  Same energy as sa.c.  Usage: symsa N s p f seed sec T0 T1 L */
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
static int p,k,f;                                /* automorphism: k cycles of length p on 0..pk-1, f fixed points */
static inline int rot(int v){ return v>=p*k ? v : (v/p)*p+(v%p+1)%p; }
static int ox[M],oy[M];
static int orbit(int x,int y){ int n=0,a0=x,b0=y; do{ ox[n]=x;oy[n]=y;n++; x=rot(x);y=rot(y); }while(n<p && !((x==a0&&y==b0)||(x==b0&&y==a0))); return n; }
static double flipd(int x,int y){ double d=a[x][y]?ddel(x,y):dadd(x,y); flip(x,y); return d; }
/* flip the whole orbit of xy; returns the energy change, with the flips already applied */
static double oflip(int x,int y){ int n=orbit(x,y); double d=0; for(int i=0;i<n;i++) d+=flipd(ox[i],oy[i]); return d; }
int main(int c,char**v){ if(c<10){fprintf(stderr,"symsa N s p f seed sec T0 T1 L\n");return 2;}
  N=atoi(v[1]);s=atoi(v[2]);p=atoi(v[3]);f=atoi(v[4]);k=(N-f)/p; if(p*k+f!=N||N>M)return 2; r=atoll(v[5])*0x9E3779B97F4A7C15ULL+1234567;
  double sec=atof(v[6]),T0=atof(v[7]),T1=atof(v[8]); long L=atol(v[9]); time_t t0=time(0); double best=1e9; long runs=0;
  while(time(0)-t0<sec){ memset(a,0,sizeof a);memset(cn,0,sizeof cn);memset(dg,0,sizeof dg); runs++; double e=energy(),lb=e;
    for(long it=0;it<L;it++){ double T=T0*pow(T1/T0,(double)it/L); if(!(it&0xFFFF)&&time(0)-t0>=sec)break; int x=rn()%N;
      if(rn()&1){ int y=rn()%N; if(x==y)continue; double d=oflip(x,y); if(d<=0||u01()<exp(-d/T))e+=d; else oflip(x,y); }
      else { if(!dg[x])continue; int y=nb[x][rn()%dg[x]],z=rn()%N; if(z==x||a[x][z])continue; double d=oflip(x,y); d+=oflip(x,z); if(d<=0||u01()<exp(-d/T))e+=d; else {oflip(x,z);oflip(x,y);} }
      if(e<lb)lb=e;
      if(e<0.5&&energy()<0.5){ printf("SOLUTION 1:");for(int i=0;i<N;i++)for(int j=0;j<i;j++)if(a[i][j])printf(" %d-%d",j,i);printf("\n");fprintf(stderr,"N=%d s=%d found run=%ld t=%lds\n",N,s,runs,(long)(time(0)-t0));return 0;} }
    if(lb<best)best=lb; }
  fprintf(stderr,"N=%d s=%d runs=%ld best=%.0f\n",N,s,runs,best); return 1; }
