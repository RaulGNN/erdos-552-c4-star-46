#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 53
/* strict parser: header "SOLUTION 1:" then tokens a-b separated by blanks, nothing else */
int main(int c,char**v){
  FILE*f=fopen(v[1],"r"); if(!f){puts("open fail");return 2;}
  static char b[1<<16]; size_t L=fread(b,1,sizeof b-1,f); b[L]=0;
  char*p=strchr(b,':'); if(!p){puts("no header");return 2;} p++;
  static int A[N][N]; int m=0,loops=0,dups=0,seen[N]={0};
  while(1){ while(*p==' '||*p=='\n'||*p=='\r'||*p=='\t')p++; if(!*p)break;
    char*e; long x=strtol(p,&e,10); if(e==p||*e!='-'){printf("PARSE ERROR at %.20s\n",p);return 2;} p=e+1;
    long y=strtol(p,&e,10); if(e==p||(*e!=' '&&*e!='\n'&&*e!=0&&*e!='\r')){printf("PARSE ERROR2 at %.20s\n",p);return 2;} p=e;
    if(x<0||y<0||x>=N||y>=N){printf("RANGE %ld %ld\n",x,y);return 2;}
    if(x==y)loops++; if(A[x][y])dups++; A[x][y]=A[y][x]=1; seen[x]=seen[y]=1; m++; }
  int ns=0; for(int i=0;i<N;i++)ns+=seen[i];
  printf("tokens=%d loops=%d dups=%d vertices_seen=%d\n",m,loops,dups,ns);
  int h[N+1]={0},mn=99,mx=0,sum=0; for(int i=0;i<N;i++){int d=0;for(int j=0;j<N;j++)d+=A[i][j];h[d]++;if(d<mn)mn=d;if(d>mx)mx=d;sum+=d;}
  printf("edges=%d min=%d max=%d hist:",sum/2,mn,mx);for(int i=0;i<=N;i++)if(h[i])printf(" %d:%d",i,h[i]);puts("");
  /* test 1: codegrees */
  int mc=0,zero=0; for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){int k=0;for(int t=0;t<N;t++)k+=A[i][t]&&A[j][t]; if(k>mc)mc=k; if(!k)zero++;}
  printf("max codegree=%d pairs with codegree 0=%d\n",mc,zero);
  /* test 2: literal enumeration of ordered closed 4-walks on distinct vertices */
  long q=0; for(int a=0;a<N;a++)for(int d=0;d<N;d++)if(d!=a&&A[a][d])for(int e=0;e<N;e++)if(e!=a&&e!=d&&A[d][e])for(int g=0;g<N;g++)if(g!=a&&g!=d&&g!=e&&A[e][g]&&A[g][a])q++;
  printf("ordered 4-cycles=%ld (4-cycles=%ld)\n",q,q/8);
  /* complement max degree: does complement contain K_{1,46}? */
  int cm=0;for(int i=0;i<N;i++){int d=0;for(int j=0;j<N;j++)if(j!=i&&!A[i][j])d++;if(d>cm)cm=d;}
  printf("complement max degree=%d (K_{1,46} in complement: %s)\n",cm,cm>=46?"YES":"no");
  puts((ns==N&&!loops&&!dups&&mc<=1&&q==0&&mn>=7)?"VERDICT PASS":"VERDICT FAIL");
  return 0;}
