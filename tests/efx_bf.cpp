// Exact brute force: does an EFX0 allocation exist? Integers only, 64-bit masks.
// Random instances: each agent values exactly 4 goods a>b>c>d>0, critical (a<b+c+d);
// a share p of the agents is light mild (b<c+d<a, a>b+c), tops are shared.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
int n,m; int v[8][16];
static inline int val(int i,u64 S){int s=0;for(int g=0;g<m;g++)if(S>>g&1)s+=v[i][g];return s;}
bool efx(const vector<u64>&X){
  for(int i=0;i<n;i++){int vi=val(i,X[i]);
    for(int j=0;j<n;j++)if(j!=i){u64 B=X[j];
      for(int h=0;h<m;h++)if(B>>h&1){ if(val(i,B&~(1ULL<<h))>vi)return false;}}}
  return true;}
int main(int argc,char**argv){
  int seed=atoi(argv[1]); n=atoi(argv[2]); m=atoi(argv[3]); long T=atol(argv[4]); int ntop=atoi(argv[5]);
  mt19937 rng(seed); long cnt=0,light=0; 
  for(long it=0;it<T;it++){
    memset(v,0,sizeof v); int nl=0;
    for(int i=0;i<n;i++){
      int a,b,c,d; int kind=rng()%10;
      while(1){ d=1+rng()%20; c=d+1+rng()%20; b=c+1+rng()%20; 
        if(kind<6){ // light mild
          if(!(b<c+d))continue; if(b+c+1>=b+c+d)continue; a=b+c+1+rng()%(d-1); if(!(a>b+c&&a<b+c+d&&c+d<a))continue; nl++; }
        else if(kind<8){ // heavy mild or severe
          if(!(b<c+d))continue; a=b+1+rng()%c; if(a>b+c)continue; }
        else { a=b+1+rng()%(c+d); if(a>=b+c+d)continue; }
        break;}
      int top=rng()%ntop; vector<int> gs; for(int g=ntop;g<m;g++)gs.push_back(g); for(int g=0;g<ntop;g++)if(g!=top&&rng()%3==0)gs.push_back(g);
      shuffle(gs.begin(),gs.end(),rng);
      v[i][top]=a; v[i][gs[0]]=b; v[i][gs[1]]=c; v[i][gs[2]]=d;
    }
    // enumerate n^m allocations
    vector<int> as(m,0); bool found=false; vector<u64> X(n);
    while(!found){
      fill(X.begin(),X.end(),0); for(int g=0;g<m;g++)X[as[g]]|=1ULL<<g;
      if(efx(X)){found=true;break;}
      int g=0; while(g<m&&++as[g]==n){as[g]=0;g++;} if(g==m)break;
    }
    cnt++; light+=nl;
    if(!found){ printf("NO EFX0: seed %d it %ld\n",seed,it); for(int i=0;i<n;i++){for(int g=0;g<m;g++)printf("%d ",v[i][g]);puts("");} return 1; }
  }
  printf("seed %d n %d m %d: %ld instances, %ld light agents, all have EFX0\n",seed,n,m,cnt,light);
}
