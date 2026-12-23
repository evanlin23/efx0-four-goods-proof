// The proof of ALGO_TARGET4.md run as an algorithm. Every step is checked with exact integers:
// new state valid + admissible + in TT*, key (Phi,Sigma,|C|,-Lambda) strictly larger, final split raw EFX0.
// usage: algo gen MODE nmin nmax mextra seconds seed | algo file REPS SEED < instances | algo plant MAXNODES seconds seed
// | algo fuzz MAXNODES seconds seed | algo full NMAX seconds seed | algo f1 (the referee's state for Lemma 6.4).
// Compile with -DBROKEN=1..12 for the controls (see TESTS.md). HYP=1 also asserts the hypotheses of the lemmas (default for BROKEN=0).
// instances: ("name n m" / "k g v g v ..")
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long M; typedef long long ll;
#define PC __builtin_popcountll
#ifndef BROKEN
#define BROKEN 0
#endif
#ifndef HYP
#define HYP (BROKEN==0)
#endif
mt19937_64 rng; int rnd(int k){return k<=1?0:rng()%k;}
struct Fail{string s;}; [[noreturn]] void fail(string s){throw Fail{s};}
#define CHECK(c,s) do{if(!(c))fail(s);}while(0)
#define HCHECK(c,s) do{if(HYP&&!(c))fail(string("hypothesis: ")+s);}while(0)
map<string,ll> cnt;vector<string> ev;bool rec=false;void note(const string&x){cnt[x]++;if(rec)ev.push_back(x);}
int n,m; ll V[24][64];
struct Ag{int g[4];ll v[4];int k;M R;bool mild,light,lockd;vector<M> adm;map<M,int> phi;} A[24];
ll val(int i,M X){ll s=0;for(X&=A[i].R;X;X&=X-1)s+=V[i][__builtin_ctzll(X)];return s;}
bool safe(int i,M B){return 2*val(i,B)>=val(i,A[i].R);}
bool initInst(){for(int i=0;i<n;i++){Ag&a=A[i];a=Ag();vector<pair<ll,int>>s;for(int g=0;g<m;g++)if(V[i][g]>0)s.push_back({-V[i][g],g});sort(s.begin(),s.end());a.k=s.size();if(a.k<3||a.k>4)return false;
  for(int j=0;j<4;j++){a.g[j]=j<a.k?s[j].second:-1;a.v[j]=j<a.k?-s[j].first:0;if(j<a.k)a.R|=1ull<<a.g[j];}
  ll x=a.v[0],b=a.v[1],c=a.v[2],d=a.v[3];if(x>=b+c+d)return false;set<ll>S;for(M X=a.R;;X=(X-1)&a.R){if(!S.insert(val(i,X)).second)return false;if(!X)break;}
  a.mild=a.k==4&&b<c+d&&c+d<x;a.light=a.k==4&&x>b+c;a.lockd=a.k==4&&x<b+d&&x+d<b+c;
  vector<pair<ll,M>>o;M top=1ull<<a.g[0];for(M X=a.R;;X=(X-1)&a.R){int p=PC(X);bool ok=p<=1||safe(i,X);ll pi=val(i,X);
    if(p==2&&!(X&top)&&pi>x)ok=true;if(a.mild&&X==(1ull<<a.g[2]|1ull<<a.g[3]))ok=true;if(a.lockd&&X==(top|1ull<<a.g[3])){ok=true;pi=b+d;}
    if(ok){a.adm.push_back(X);o.push_back({pi,X});}if(!X)break;}
  sort(o.begin(),o.end());int f=0;ll last=-1;map<M,int>&ph=a.phi;for(auto&q:o){if(q.first!=last){f+=1+rnd(3);last=q.first;}ph[q.second]=f;}
  if(a.mild){M bb=1ull<<a.g[1],K=1ull<<a.g[2]|1ull<<a.g[3];int f0=ph[bb],f1=ph[top];for(auto&q:ph){if(q.first==K)q.second=0;else if(val(i,q.first)<=b)q.second-=f0;else if(q.first==top)q.second=1;else q.second=q.second-f1+1;}}
 }return true;}
M Bb(int i){return 1ull<<A[i].g[1];} M Kk(int i){return 1ull<<A[i].g[2]|1ull<<A[i].g[3];} M Top(int i){return 1ull<<A[i].g[0];}
vector<M> edgesAt(int i,M B){vector<M>r;M F=A[i].R&~B;ll b=val(i,B);for(M X=F;X;X=(X-1)&F)if(val(i,X)>b){bool mn=true;for(M Y=X;Y;Y&=Y-1)if(val(i,X&~(Y&-Y))>b)mn=false;if(mn)r.push_back(X);}return r;}
struct Arc{int m=-1,x=-1;M T=0,D=0;bool soft=false;vector<int> path;M g=0;}; // path: tree q1..qk (empty: root)
struct State{vector<M>B;map<int,M>C;}; // C: lazy u -> T_u
struct Ctx{State P;M J=0,need=0;vector<vector<M>>E;vector<char>frozen,live,inS,inQ,soft,lazy,low;vector<int>zt/*good->agent*/,nt;int Phi=0,Lam=0;ll Sig=0;
 bool U(int i)const{return soft[i]||lazy[i];}};
Ctx build(const State&P){Ctx c;c.P=P;c.E.resize(n);M u=0;for(int i=0;i<n;i++){CHECK(!(u&P.B[i]),"overlap");u|=P.B[i];}c.J=((m==64?0:(1ull<<m))-1)&~u;
 for(int i=0;i<n;i++){CHECK(A[i].phi.count(P.B[i]),"inadmissible base");c.E[i]=edgesAt(i,P.B[i]);for(M T:c.E[i])if(PC(T)==1)c.need|=T;}
 CHECK(!(c.need&c.J),"V1");for(int i=0;i<n;i++){CHECK(PC(P.B[i])<2||!(P.B[i]&c.need),"V2");for(int j=0;j<n;j++)if(j!=i)for(M T:c.E[j])CHECK(!((T&~P.B[i])==0&&T!=P.B[i]),"V3");}
 c.frozen.assign(n,0);c.live=c.inS=c.inQ=c.soft=c.lazy=c.low=c.frozen;c.zt.assign(m,-1);c.nt.assign(m,-1);
 for(int i=0;i<n;i++){M B=P.B[i];c.frozen[i]=PC(B)==1&&(B&c.need);c.live[i]=!safe(i,B);int f=A[i].phi[B];c.Sig+=f;
  if(A[i].mild){c.low[i]=val(i,B)<A[i].v[0];if(!c.low[i])c.Phi++;c.lazy[i]=B==Kk(i);c.soft[i]=B==Bb(i)&&!c.frozen[i];if(c.lazy[i])c.Lam++;}else c.Phi++;}
 for(int i=0;i<n;i++){if(c.live[i]&&!c.frozen[i]&&!c.U(i)){if(PC(P.B[i])==1)c.inS[i]=1;else if(PC(P.B[i])>=2){c.inQ[i]=1;CHECK(c.E[i].size()==1&&PC(c.E[i][0])==2,"Q edge");}}}
 for(int g=0;g<m;g++){bool lo=false;vector<int>u;for(int i=0;i<n;i++)if(A[i].mild&&A[i].g[0]==g&&c.low[i]){lo=true;if(c.U(i))u.push_back(i);}if(!lo)continue;
  for(int i=0;i<n;i++)if(A[i].mild&&A[i].g[0]==g&&P.B[i]==(1ull<<g))c.zt[g]=i;CHECK(c.zt[g]>=0,"not in TT*");if(u.size())c.nt[g]=u[rnd(u.size())];}
 return c;}
typedef vector<M> NB; const M NONE=~0ull;
struct Out{bool split;State P;vector<M>X;};
struct Solver{Ctx c;string why;vector<Arc> arc;vector<char> loaded;M Y;
 M B(int i){return c.P.B[i];}
 M tq(int q){ M E=c.E[q][0]; // top of the edge: b for {a,d} locked, otherwise a
   return (E&Top(q))?Top(q):Bb(q);}
 vector<int> kids(int y){vector<int>r;for(int q=0;q<n;q++)if(q!=y&&c.inQ[q]&&!(c.E[q][0]&~(B(y)|c.J)))r.push_back(q);return r;}
 int chainNext(int y){for(int q=0;q<n;q++)if(q!=y&&c.inQ[q]&&c.E[q][0]==B(y))return q;return -1;}
 vector<int> chain(int u){vector<int>r{u};if(c.lazy[u])while(1){int q=chainNext(r.back());if(q<0)break;r.push_back(q);CHECK((int)r.size()<=n,"chain cycle");}return r;}
 int needer(int y){M g=B(y);int gi=__builtin_ctzll(g);if(c.zt[gi]==y){if(c.nt[gi]>=0)return c.nt[gi];}vector<int>r,lo;for(int i=0;i<n;i++)if(i!=y)for(M T:c.E[i])if(T==g){r.push_back(i);if(A[i].mild&&Top(i)==g&&c.low[i])lo.push_back(i);}
  CHECK(r.size(),"no needer");return lo.size()?lo[0]:r[0];}
 bool isNodeZ(int x){if(PC(B(x))!=1)return false;int g=__builtin_ctzll(B(x));return c.zt[g]==x&&c.nt[g]>=0;}
 int node(int z){return c.nt[__builtin_ctzll(B(z))];}
 State fin(NB&N){State Q=c.P;Q.C.clear();for(int i=0;i<n;i++)if(N[i]!=NONE)Q.B[i]=N[i];return Q;}
 void set(NB&N,int i,M X){CHECK(N[i]==NONE,"agent moved twice");N[i]=X;}
 // the owner of arc a gives W away (W = part of T that is taken by the exit)
 void give(NB&N,const Arc&a,M W){auto ch=chain(a.m);for(size_t i=1;i<ch.size();i++){set(N,ch[i],c.E[ch[i]][0]);HCHECK(ph(ch[i],N[ch[i]])>ph(ch[i],B(ch[i])),"4.1 chain agent rises");}
  if(a.path.empty()){CHECK(!(W&~(B(ch.back())|c.J)),"give root");return;}
  for(int i=a.path.size()-1;i>=0;i--){int q=a.path[i],par=i?a.path[i-1]:ch.back();M E=c.E[q][0];(void)par;
   if((B(q)&~W)){set(N,q,tq(q)|(B(q)&~W));CHECK(PC(N[q])==2,"path pair");W=tq(q);}
   else{set(N,q,E);W=E&~a.g;}
   CHECK(!(W&~B(par)),"path parent");HCHECK(PC(N[q])==2&&ph(q,N[q])>=ph(q,B(q))&&(i||ph(q,N[q])>ph(q,B(q))),"4.1 path agent");}
 }
 int ph(int i,M X){auto it=A[i].phi.find(X);CHECK(it!=A[i].phi.end(),"new base not admissible");return it->second;}
 bool inside(M T,M X){return !(T&~X)&&T!=X;} // strictly inside
 M zone(int u){M r=0;vector<int>st{u};int k=0;while(st.size()){CHECK(++k<=n,"zone cycle");int y=st.back();st.pop_back();r|=B(y);for(int q:kids(y))st.push_back(q);}return r;}
 // Lemma 3.1: (E1)-(E5), and (S1) or (S2). kind 0: a strict event is claimed. 1: 6.4 and 7.3, where Lemma 7.1 is asserted without one. 2: Step 2, soft to K
 void check31(NB&N,int kind){if(!HYP)return;note("  exchange checked");M nw=0,old=0;for(int i=0;i<n;i++){M b=N[i]==NONE?B(i):N[i];HCHECK(!(nw&b),"bases disjoint");nw|=b;}
  vector<char>fal(n,0),recv(n,0);
  auto lowt=[&](int g){vector<int>r;for(int i=0;i<n;i++)if(A[i].mild&&A[i].g[0]==g&&c.low[i])r.push_back(i);return r;};
  for(int i=0;i<n;i++)if(c.frozen[i])old|=B(i);
  HCHECK(!(old&~nw),"E1: frozen good into J");
  for(int i=0;i<n;i++)if(N[i]!=NONE&&PC(N[i])>=2)HCHECK(!(N[i]&old),"E1: frozen good into a set");
  for(int i=0;i<n;i++)if(N[i]!=NONE&&PC(B(i))==1){int g=__builtin_ctzll(B(i));if(c.zt[g]!=i)continue;auto lo=lowt(g);if(lo.empty())continue;int r=-1;for(int j:lo)if(N[j]==B(i))r=j;HCHECK(r>=0,"E5");if(ph(i,N[i])<ph(i,B(i))){HCHECK(N[i]==Bb(i)||N[i]==Kk(i),"E2: faller");fal[i]=1;recv[r]=1;}}
  for(int i=0;i<n;i++)if(N[i]!=NONE&&!fal[i])HCHECK(ph(i,N[i])>=ph(i,B(i))&&!(A[i].mild&&B(i)==Kk(i)&&N[i]==Bb(i)),"E2");
  bool tri=false;for(int i=0;i<n;i++)if(N[i]!=NONE){int k=PC(N[i]);HCHECK(k<=3,"E3: four goods");if(k<3)continue;tri=true;M T=N[i];HCHECK(find(c.E[i].begin(),c.E[i].end(),T)!=c.E[i].end(),"E3: no edge");
   auto cl=[&](int o){for(int x=0;x<n;x++)if(x!=o)for(M S:c.E[x])if(inside(S,T))return false;return true;};
   bool ok=!(T&~c.J)&&cl(-1);for(int o=0;o<n&&!ok;o++)if(N[o]!=NONE&&o!=i&&!c.frozen[o]&&!(T&~(B(o)|c.J))&&cl(o))ok=true;HCHECK(ok,"E3: no claim on a mover");}
  int nf=0;for(int f=0;f<n;f++)if(fal[f]){nf++;if(N[f]==Bb(f))for(int i=0;i<n;i++)if(i!=f)HCHECK(!inside(Kk(f),N[i]==NONE?B(i):N[i]),"E4");}
  if(nf&&tri)note("  faller and three-good base");if(nf>1)note("  two or more fallers");
  bool st=false;for(int i=0;i<n;i++)if(N[i]!=NONE){if(!fal[i]&&!recv[i]&&ph(i,N[i])>ph(i,B(i)))st=true;if(PC(B(i))==1&&c.zt[__builtin_ctzll(B(i))]==i&&lowt(__builtin_ctzll(B(i))).size()&&find(c.E[i].begin(),c.E[i].end(),N[i])!=c.E[i].end())st=true;}
  if(kind==3)return;if(kind==0)HCHECK(st,"neither S1 nor S2");
  if(kind==2)HCHECK(!st,"soft to K is a plateau");
  if(kind==1&&!st){if(c.P.C.size())note("  7.1 with C not empty");for(int i=0;i<n;i++)if(N[i]!=NONE)HCHECK(fal[i]||(recv[i]&&ph(i,B(i))==0&&N[i]==Top(i))||(c.soft[i]&&N[i]==Kk(i)),"7.1 movers");for(auto&q:c.P.C)HCHECK(N[q.first]==NONE,"7.1 committed agent moves");}}
 // Section 5: regions are disjoint, held bundles are harmless, landings are unique
 vector<int> landed;void land(const Arc&a){if(!HYP||!a.soft)return;for(int j:landed)HCHECK(j!=a.x,"5.2 double landing");landed.push_back(a.x);HCHECK(a.T&zone(a.m),"5.2 landing misses the zone");}
 void checkHeld(){if(!HYP)return;for(auto&q:extra){M X=B(q.first)|q.second;HCHECK(!c.frozen[q.first],"frozen holder");for(int x=0;x<n;x++)if(x!=q.first)for(M T:c.E[x])HCHECK(!inside(T,X),"held bundle contains an edge");}}
 void checkRegions(){if(!HYP)return;M u=0;for(int i=0;i<n;i++)if(c.inS[i]||c.U(i)){M z=zone(i);HCHECK(!(z&(u|c.J)),"zones meet");u|=z;if(loaded[i]){M D=arc[i].D;HCHECK(!(D&u)&&!(D&~c.J)&&!(D&Y),"costs meet");u|=D;HCHECK(!(arc[i].T&~(z|D))&&(arc[i].T&z),"region");}}}
 // ---- walks. Follow from exit x (which is entered with its complete edge T already set) to a node.
 // returns node; last = agent that gives to z_t; drop: last gives only b_z
 struct Walk{int end=-1;int last=-1;vector<int>via;};
 // where does the arc of agent u lead (following hard arcs of S, frozen agents, landings)?
 Walk trace(const Arc&a0){Walk w;const Arc*a=&a0;int st=0;while(1){CHECK(++st<4*n+4,"walk cycle");w.last=a->m;
   if(a->soft){w.via.push_back(a->x);CHECK(loaded[a->x],"landing on unloaded");a=&arc[a->x];continue;}
   int x=a->x;if(isNodeZ(x)){w.end=node(x);return w;}
   while(!c.inS[x]){CHECK(c.frozen[x],"walk leaves frozen/S");int y=needer(x);CHECK(!isNodeZ(x),"node z by need");x=y;}
   CHECK(loaded[x],"S not loaded");a=&arc[x];}}
 // carry out; stopAt: landing on this agent ends the leg. dropLast: cheap last step. returns the end agent
 int carry(NB&N,const Arc&a0,bool dropLast,int stopAt=-1){const Arc*a=&a0;int st=0;while(1){CHECK(++st<4*n+4,"carry cycle");
   if(a->soft){give(N,*a,a->T&~a->D);set(N,a->x,a->T);if(a->x==stopAt)return stopAt;a=&arc[a->x];continue;}
   int x=a->x;if(isNodeZ(x)){int p=node(x);if(dropLast){M b=Bb(x);CHECK(!(b&c.J),"cheap: b in J");give(N,*a,b);set(N,x,b);note("  cheap steps");}else{give(N,*a,a->T&~a->D);set(N,x,a->T);}set(N,p,Top(x));return p;}
   give(N,*a,a->T&~a->D);set(N,x,a->T);
   while(!c.inS[x]){int y=needer(x);set(N,y,B(x));x=y;}
   a=&arc[x];}}
 // ---- placement of a pile on the zone of main mm; shields for unloaded soft agents
 struct Pl{vector<pair<int,M>> held;vector<pair<int,M>> sh;vector<Arc> arcs;bool ownK=false;Arc own;};
 Pl place(int mm,M pile,bool shields){Pl r;auto ch=chain(mm);int e=ch.back();M D=0;struct Bd{int y;M ex;vector<int>path;M g;};vector<Bd>b;auto kd=kids(e);
  for(M s=pile;s;s&=s-1){M g=s&-s;vector<int>o;for(int q:kd)if(c.E[q][0]&g)o.push_back(q);if(o.empty())continue;D|=g;vector<int>p{o[rnd(o.size())]};
   while(1){vector<int>o2;for(int q:kids(p.back()))if(!(c.E[q][0]&~(B(p.back())|g)))o2.push_back(q);if(o2.empty())break;p.push_back(o2[rnd(o2.size())]);CHECK((int)p.size()<=n,"tree cycle");}
   b.push_back({p.back(),g,p,g});}
  b.insert(b.begin(),{e,pile&~D,{},0});
  if(shields)for(int j=0;j<n;j++)if(c.soft[j]&&!loaded[j]&&j!=mm)for(auto&q:b){M X=B(q.y)|q.ex;if(!(Kk(j)&~X)&&X!=Kk(j)){M t=Kk(j)&q.ex;if(BROKEN==3)continue;if(!t){CHECK(!q.path.empty(),"shield at root impossible");t=q.ex;}vector<M>o;for(M s=t;s;s&=s-1)o.push_back(s&-s);M g=o[rnd(o.size())];q.ex&=~g;r.sh.push_back({j,g});break;}}
  for(auto&q:b){r.held.push_back({q.y,q.ex});M X=B(q.y)|q.ex;vector<pair<M,int>>ed;for(int x=0;x<n;x++)if(x!=q.y)for(M T:c.E[x])if(!(T&~X)&&T!=X){if(x==mm){if(q.path.empty())continue;}ed.push_back({T,x});}
   for(auto&t:ed){bool mn=true;for(auto&s:ed)if(s.first!=t.first&&!(s.first&~t.first))mn=false;if(!mn&&BROKEN!=10)continue;Arc a;a.m=mm;a.x=t.second;a.T=t.first;a.path=q.path;a.g=q.g;a.D=a.path.empty()?a.T&c.J:q.g;a.soft=c.soft[a.x]&&a.T==Kk(a.x);
     CHECK(PC(a.T)>1,"needed good in a bundle");
     // same T hard and soft: both are kept
     if(a.x==mm){r.ownK=true;r.own=a;continue;}CHECK(!c.inQ[a.x],"exit in Q");r.arcs.push_back(a);}}
  if(r.arcs.size()&&rnd(2)){auto all=allArcs(mm,pile,shields);HCHECK(all.size(),"no arc by definition");if(all.size())r.arcs=all;note("  arc by definition");}
  return r;}
 // all arcs of mm in the pile, from the definition in Section 4 (without landings on members of N, except T = B_e)
 vector<Arc> allArcs(int mm,M pile,bool sh){vector<Arc>r;auto ch=chain(mm);int e=ch.back();auto add=[&](int x,M T,vector<int>path,M g){if(x==mm||x==e||c.inQ[x])return;Arc a;a.m=mm;a.x=x;a.T=T;a.path=path;a.g=g;a.D=path.empty()?T&pile:g;a.soft=c.soft[x]&&T==Kk(x);if(sh&&a.soft&&!loaded[x]&&!(path.empty()&&T==B(e)))return;r.push_back(a);};
  for(int x=0;x<n;x++)if(x!=e)for(M T:c.E[x])if(PC(T)>1&&!(T&~(B(e)|pile))){bool ok=true;for(int y=0;y<n&&ok;y++)if(y!=e)for(M S:c.E[y])if(inside(S,T))ok=false;if(ok)add(x,T,{},0);}
  for(M s=pile;s;s&=s-1){M g=s&-s;vector<int>p;int lim=0;function<void(int)>go=[&](int y){for(int q:kids(y))if(!(c.E[q][0]&~(B(y)|g))&&(p.size()||(c.E[q][0]&g))){if(++lim>200)return;p.push_back(q);for(int x=0;x<n;x++)for(M T:c.E[x])if(PC(T)>1&&(T==B(q)||(PC(T)==2&&(T&g)&&!(T&~(B(q)|g)))))add(x,T,p,g);go(q);p.pop_back();}};go(e);}
  return r;}
 Out splitOut(Pl&p){Out o;o.split=true;o.P=c.P;o.X=c.P.B;for(auto&q:p.held)o.X[q.first]|=q.second;for(auto&q:p.sh)o.X[q.first]|=q.second;return o;}
 Out imp(NB&N,string w,int kind=0){why=w;check31(N,kind);Out o;o.split=false;o.P=fin(N);o.P.C=c.P.C;return o;}
 map<int,M> extra; // what loaded / other agents hold
 Out done(Pl&p,string w){why=w;checkHeld();Out o=splitOut(p);for(auto&q:extra)o.X[q.first]|=q.second;return o;}
 bool basic(Out&o){ // the elementary improvements (Lemmas 1,2,4)
  NB N(n,NONE);
  for(int x=0;x<n;x++)if(!c.frozen[x])for(M T:A[x].adm)if(PC(T)<=2&&!(T&~(B(x)|c.J))&&A[x].phi[T]>A[x].phi[B(x)]){N[x]=T;o=imp(N,"own");return true;}
  vector<pair<M,int>>ed;for(int i=0;i<n;i++)for(M T:c.E[i])if(!(T&~c.J)&&!(c.soft[i]&&T==Kk(i)))ed.push_back({T,i});
  for(auto&t:ed){bool ok=true;for(auto&s:ed)if(s.first!=t.first&&!(s.first&~t.first))ok=false;for(int j=0;j<n;j++)if(c.soft[j]&&!(Kk(j)&~t.first)&&(Kk(j)!=t.first))ok=false;if(!ok)continue;
   int x=t.second;N[x]=t.first;while(c.frozen[x]){int y=needer(x);if(N[y]!=NONE){NB L(n,NONE);int z=y;do{int w=needer(z);L[w]=B(z);z=w;}while(z!=y);o=imp(L,"frozen cycle");return true;}N[y]=B(x);x=y;}o=imp(N,"edge in J");return true;}
  // frozen cycles
  for(int s=0;s<n;s++){int x=s;for(int k=0;k<=n&&c.frozen[x];k++)x=needer(x);if(c.frozen[x]){int z=x;do{int w=needer(z);N[w]=B(z);z=w;}while(z!=x);o=imp(N,"frozen cycle");return true;}}
  // cycles of children in Q
  vector<int>par(n,-1);for(int y=0;y<n;y++)if(c.inQ[y])for(int q:kids(y))par[q]=y;
  for(int s=0;s<n;s++)if(c.inQ[s]){int x=s;for(int k=0;k<=n&&x>=0;k++)x=par[x];if(x<0)continue;vector<int>cy;int z=x;do{cy.push_back(z);z=par[z];}while(z!=x);bool allin=true;for(int q:cy)if(!A[q].lockd)allin=false;
   if(allin)for(int q:cy)N[q]=c.E[q][0];else for(size_t i=0;i<cy.size();i++){int q=cy[i];int ch=cy[(i+cy.size()-1)%cy.size()];N[q]=tq(q)|(B(q)&~tq(ch));}
   o=imp(N,"Q cycle");return true;}
  return false;}
 Out run(){NB N(n,NONE);Out o;arc.assign(n,Arc());loaded.assign(n,0);if(basic(o))return o;
  bool any=false;for(int i=0;i<n;i++)any|=c.live[i];if(!any){why="nobody live";o.split=true;o.P=c.P;o.X=c.P.B;o.X[rnd(n)]|=c.J;return o;}
  Y=c.J;
  for(int i=0;i<n;i++)if(c.live[i]&&!B(i)){Pl p=place(i,Y,true);CHECK(p.arcs.empty()&&!p.ownK,"empty holder blocked");return done(p,"empty holder");}
  for(auto&u:c.P.C){int e=chain(u.first).back();Arc a;a.m=u.first;a.T=u.second;a.D=a.T&c.J;CHECK(c.lazy[u.first],"commit of non-lazy");CHECK(!(a.T&~(B(e)|c.J))&&!(B(e)&~a.T)&&a.D,"commit shape");
   for(int x=0;x<n;x++)if(x!=e)for(M T:c.E[x]){CHECK(!(!(T&~a.T)&&T!=a.T),"commit is no claim");if(T==a.T)a.x=x;}CHECK(a.x>=0,"commit without owner");CHECK(!(a.D&~Y),"commit costs overlap");arc[u.first]=a;loaded[u.first]=1;Y&=~a.D;extra[e]|=a.D;HCHECK(a.x!=u.first&&!c.inQ[a.x]&&PC(B(a.x))==1&&Top(a.x)==B(a.x),"Step 0: a commit is an arc");note("  old commit loaded");}
  // Phase 1: load S
  vector<int>Sv,So,La;for(int i=0;i<n;i++){if(c.inS[i])Sv.push_back(i);if(c.soft[i])So.push_back(i);if(c.lazy[i])La.push_back(i);}shuffle(Sv.begin(),Sv.end(),rng);shuffle(So.begin(),So.end(),rng);
  for(int v:Sv){Pl p=place(v,Y,true);if(p.ownK){give(N,p.own,p.own.T&~p.own.D);set(N,v,p.own.T);return imp(N,"own edge in tree (S)");}if(p.arcs.empty())return done(p,"split at S");Arc a=p.arcs[rnd(p.arcs.size())];CHECK(!a.soft,"S lands");CHECK(a.D&&!(a.D&~Y),"S cost");CHECK((a.T&B(v))||a.path.size(),"S edge in J");arc[v]=a;loaded[v]=1;Y&=~a.D;extra[v]|=a.D;}
  // cycles of the successor map outside U
  {auto nx=[&](int x){return c.inS[x]?arc[x].x:needer(x);};for(int s:Sv){int x=s;bool cyc=true;for(int k=0;k<=2*n;k++){if(isNodeZ(x)){cyc=false;break;}CHECK(c.inS[x]||c.frozen[x],"successor");x=nx(x);}if(!cyc)continue;int z=x;do{if(c.inS[z]){give(N,arc[z],arc[z].T&~arc[z].D);set(N,arc[z].x,arc[z].T);z=arc[z].x;}else{int y=needer(z);set(N,y,B(z));z=y;}}while(z!=x);return imp(N,"S cycle");}}
  if(So.size()||La.size())for(int s:Sv){int x=s;for(int k=0;!isNodeZ(x);k++){HCHECK(k<=2*n,"5.1");if(k>2*n)break;x=c.inS[x]?arc[x].x:needer(x);}}
  if(So.empty()&&La.empty()){CHECK(Sv.empty(),"S without U");vector<int>q;for(int i=0;i<n;i++)if(c.inQ[i]&&kids(i).empty())q.push_back(i);CHECK(q.size(),"no leaf");Pl p;p.held.push_back({q[rnd(q.size())],Y});return done(p,"only Q");}
  vector<char>rel(n,0); // agent has given its cost back
  // a loaded agent u is relieved of its base from outside: head() sets what u and the giver get. If the leg of u comes back
  // to u or to an agent that is landed on in this leg, only that cycle is carried out.
  auto alone=[&](int u,function<void(NB&)>head,string w){NB L(n,NONE);HCHECK(loaded[u]&&c.U(u),"6.3: u loaded");Walk q=trace(arc[u]);bool dr=rel[q.last];CHECK(!dr||c.inS[q.last]||BROKEN,"released last giver not in S");bool in=BROKEN==8?false:q.end==u||find(q.via.begin(),q.via.end(),q.end)!=q.via.end();
    if(in){if(q.end!=u)w+=" (inner cycle)";else w+=" (cycle)";carry(L,arc[q.end],dr);}else{head(L);carry(L,arc[u],dr);}if(dr)w+=" released";return imp(L,w);};
  auto selfstart=[&](int j){return alone(j,[&](NB&L){set(L,j,Kk(j));},"self-start");};
  // Phase 2: load the soft agents
  if(BROKEN!=12)for(int v:So){Pl p=place(v,Y,true);if(p.ownK){give(N,p.own,p.own.T&~p.own.D);set(N,v,Kk(v));return imp(N,"own K in tree");}
   if(p.arcs.empty())return done(p,"split at soft");Arc a=p.arcs[rnd(p.arcs.size())];
   if(a.soft&&BROKEN!=11&&!(a.T&~Y)){HCHECK(loaded[a.x],"Step 2: landing on an agent not loaded");return selfstart(a.x);}
   if(a.path.empty()&&!(a.T&B(v))){CHECK((Kk(v)&~a.T)==0,"hard edge in J without K_v");N[v]=Kk(v);HCHECK(PC(a.T)==3,"Step 2: T is K and one good");o=imp(N,"soft to commit",2);o.P.C[v]=a.T;return o;}
   CHECK(a.D&&!(a.D&~Y),"soft cost");if(a.soft)HCHECK(loaded[a.x],"landing on an agent not loaded");land(a);arc[v]=a;loaded[v]=1;Y&=~a.D;extra[v]|=a.D;}
  checkRegions();checkHeld();
  // Phase 3: the path through U
  struct Leg{int m;Arc a;bool cheap;vector<int>via;int end;};vector<Leg>L;vector<int>vis(n,-1); // vis: leg index in which agent occurs
  int v=vector<int>(La.size()?La:So)[0];{vector<int>al=La;al.insert(al.end(),So.begin(),So.end());v=al[rnd(al.size())];}
  auto closeAt=[&](int p,Leg last,string w){ // p visited; cycle from p to last
   NB K(n,NONE);L.push_back(last);int i=vis[p];
   for(size_t k=i;k<L.size();k++){bool fst=k==(size_t)i,lst=k+1==L.size();Leg&l=L[k];int stop=lst?p:-1;const Arc&st=(fst&&l.m!=p)?arc[p]:l.a;
     carry(K,st,l.cheap,stop);}
   for(size_t k=i;k<L.size();k++)if(L[k].cheap){bool lst=k+1==L.size();note(string("  cycle has ")+(lst?"closing ":"")+"cheap leg");}return imp(K,w);};
  auto start=[&](int z,M beta,string w){int p=node(z);if(!loaded[p]){CHECK(c.lazy[p],"unloaded soft");NB K(n,NONE);set(K,z,beta);set(K,p,Top(z));return imp(K,w+" lazy node",1);}
    return alone(p,[&](NB&K){set(K,z,beta);set(K,p,Top(z));},w+" loaded node");};
  if(BROKEN==9)for(auto&q:c.P.C){Arc&a=arc[q.first];if(isNodeZ(a.x)&&!loaded[node(a.x)]&&(Bb(a.x)&a.D))return start(a.x,Bb(a.x),"6.4 with b in the cost of a commit");}
  vector<vector<char>> used; // agents of U, S and frozen agents of each leg
  auto legSet=[&](const Leg&l){vector<char>r(n,0);if(!HYP)return r;const Arc*a=&l.a;r[l.m]=1;while(1){int x=a->x;HCHECK(!r[x],"6.1: agent twice on a leg");r[x]=1;if(a->soft){a=&arc[x];continue;}if(isNodeZ(x))break;while(!c.inS[x]){x=needer(x);HCHECK(!r[x],"6.1: agent twice on a leg");r[x]=1;}a=&arc[x];}return r;};
  auto checkI=[&](){if(!HYP)return;for(int l=0;l<n;l++)if(rel[l]){const Arc&a=arc[l];HCHECK(loaded[l]&&!a.soft&&isNodeZ(a.x)&&vis[node(a.x)]>=0&&!(Bb(a.x)&a.D),"(I)");if(c.soft[l]){bool ok=false;for(auto&q:L)for(int j:q.via)ok|=j==l;HCHECK(ok,"(I): soft and not landed on");}else HCHECK(c.inS[l],"(I): released agent in C");}};
  for(int step=0;;step++){CHECK(step<=n,"path too long");Leg l;l.m=v;l.cheap=false;M store=0;vis[v]=L.size();checkI();
   if(loaded[v])l.a=arc[v];
   else{Pl p=place(v,Y,false);CHECK(!p.ownK,"lazy own edge");if(p.arcs.empty())return done(p,"split at lazy");
    Arc a=p.arcs[rnd(p.arcs.size())];M Be=B(chain(v).back());
    auto isDirect=[&](const Arc&q){return !q.soft&&isNodeZ(q.x);};
    // case 3
    auto karc=[&](Out&r){if(a.soft||a.path.size()||PC(a.T)!=3||BROKEN==1)return false;vector<int>ms;for(int u=0;u<n;u++)if(vis[u]>=0&&c.U(u))ms.push_back(u);int best=-1,bp=-1;
      for(int u:ms){int z=c.zt[A[u].g[0]];if(z==a.x||c.nt[A[u].g[0]]!=u)continue;if(!(Kk(z)&~a.T)){int pos=vis[u]*100;if(L.size()>(size_t)vis[u])for(size_t k=0;k<L[vis[u]].via.size();k++)if(L[vis[u]].via[k]==u)pos+=k+1;if(pos>bp){bp=pos;best=u;}}}
      if(best<0)return false;int z=c.zt[A[best].g[0]];NB K(n,NONE);int i=vis[best];for(size_t k=i;k<L.size();k++){Leg&q=L[k];const Arc&st=(k==(size_t)i&&q.m!=best)?arc[best]:q.a;carry(K,st,q.cheap,-1);}
      give(K,a,a.T&Be);set(K,z,Kk(z));set(K,best,Top(z));r=imp(K,"K-arc",1);r.P.C[z]=a.T;return true;};
    // the cases in the order of the text; after a replacement in case 6 they start again
    for(int tr=0;;tr++){string sec=tr?"  second try, case ":"  ";auto cs=[&](int k){if(tr)note(sec+to_string(k));};
     CHECK(!(a.D&~Y),"lazy cost");
     if(a.soft&&BROKEN!=11&&!(a.T&~Y)){cs(1);return selfstart(a.x);}
     if(!a.soft&&a.path.empty()&&!(Be&~a.T)&&a.T!=Be){cs(2);Out r=imp(N,"new commit",3);r.P.C[v]=a.T;return r;}
     {Out r;if(karc(r)){cs(3);return r;}}
     l.a=a;
     if(isDirect(a)){int z=a.x,q=node(z);if(vis[q]>=0){cs(4);land(a);return closeAt(q,l,"close direct");}
      cs(5);if(Bb(z)&a.D)return start(z,Bb(z),"start, b in pile");l.cheap=BROKEN!=7;break;}
     HCHECK(PC(a.D)<=2,"case 6: three goods in the cost");
     if(PC(a.D)==2){CHECK(!tr,"case 6: two goods on the second try");HCHECK(PC(a.T)==3&&PC(a.T&Be)==1,"case 6: form of T");vector<M>o2{a.D&-a.D,a.D&(a.D-1)};M e=o2[rnd(2)];Pl p2=place(v,e,false);if(p2.arcs.size()&&BROKEN!=6){a=p2.arcs[rnd(p2.arcs.size())];HCHECK(!(a.D&~e),"cost outside g1");continue;}store=e;}
     cs(6);break;}
    land(l.a);
   }
   // follow the leg
   bool direct=!loaded[v]&&!l.a.soft&&isNodeZ(l.a.x);Walk w;{ // landings one by one: stop at a visited one
    const Arc*a=&l.a;bool closed=false;int at=-1;while(a->soft){int j=a->x;if(vis[j]>=0){closed=true;at=j;break;}CHECK(loaded[j],"landing on unloaded");l.via.push_back(j);a=&arc[j];}
    if(closed){for(int j:l.via)vis[j]=L.size();return closeAt(at,l,"close by landing");}}
   w=trace(l.a);l.end=w.end;int z=c.zt[A[w.end].g[0]];
   if(vis[w.end]>=0||find(l.via.begin(),l.via.end(),w.end)!=l.via.end()){for(int j:l.via)vis[j]=L.size();l.cheap=BROKEN==5?false:rel[w.last];return closeAt(w.end,l,loaded[v]?"close loaded":"close indirect");}
   for(int j:l.via)vis[j]=L.size();
   {auto r=legSet(l);for(auto&u:used)for(int i=0;i<n;i++)HCHECK(!(u[i]&&r[i]),"legs share an agent");used.push_back(r);HCHECK(!rel[w.last],"last giver released, path not closed");}
   if(!loaded[v]&&!direct&&l.a.D){ // the cost is kept by the last giver, which returns its own cost
     CHECK(loaded[w.last]&&!rel[w.last],"last giver");HCHECK(!c.lazy[w.last],"case 6: last giver in C");
     if(BROKEN!=4&&(Bb(z)&arc[w.last].D))return start(z,Bb(z),"start, b held");
     int e=chain(v).back();M rest=l.a.D&~store;CHECK(PC(rest)==1,"slot");Y&=~l.a.D;if(BROKEN!=2){Y|=arc[w.last].D;}rel[w.last]=1;extra[w.last]=rest;note(string("  slot at ")+(c.inS[w.last]?"S":"soft"));
     if(store){Pl p2=place(v,store,false);CHECK(p2.arcs.empty()||BROKEN==6,"holder");for(auto&q:p2.held)if(q.second)extra[q.first]|=q.second;note("  holders");}(void)e;l.cheap=true;checkHeld();}
   L.push_back(l);v=w.end;note("  path length >="+to_string(L.size()+1));}
 }};
typedef array<ll,4> Key; Key key(const Ctx&c){return {c.Phi,c.Sig,(ll)c.P.C.size(),-c.Lam};}
void checkCommits(Ctx&c){Solver s;s.c=c;M u=0;for(auto&q:c.P.C){CHECK(c.lazy[q.first],"C: not lazy");int e=s.chain(q.first).back();M D=q.second&c.J;CHECK(!(q.second&~(c.P.B[e]|c.J))&&!(c.P.B[e]&~q.second)&&D&&!(D&u),"C: shape");u|=D;bool ow=false;for(int x=0;x<n;x++)if(x!=e)for(M T:c.E[x]){CHECK(!(!(T&~q.second)&&T!=q.second),"C: not a claim");ow|=T==q.second;}CHECK(ow,"C: no owner");}}
bool efx(const vector<M>&X){M u=0;for(M x:X){if(u&x)return false;u|=x;}if(u!=((m==64?0:(1ull<<m))-1))return false;for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j)for(M s=X[j];s;s&=s-1)if(val(i,X[i])<val(i,X[j]&~(s&-s)))return false;return true;}
State init(){State P;P.B.assign(n,0);M u=0;vector<int>o(n);iota(o.begin(),o.end(),0);shuffle(o.begin(),o.end(),rng);vector<char>d(n,0);for(int i:o)if(A[i].mild&&!(u&Top(i))){P.B[i]=Top(i);u|=Top(i);d[i]=1;}for(int i:o)if(!d[i])for(int k=0;k<A[i].k;k++)if(!(u>>A[i].g[k]&1)){P.B[i]=1ull<<A[i].g[k];u|=P.B[i];break;}return P;}
// adds random commits to a regular state
void addCommits(State&P){P.C.clear();Solver s;s.c=build(P);if(rnd(4)==0)return;Ctx&c=s.c;M u=0;vector<int>o;for(int i=0;i<n;i++)if(c.lazy[i])o.push_back(i);shuffle(o.begin(),o.end(),rng);
 for(int v:o){int e=s.chain(v).back();vector<M>k;for(int x=0;x<n;x++)if(x!=e)for(M T:c.E[x])if(PC(T)==3&&!(P.B[e]&~T)&&!(T&~P.B[e]&~(c.J&~u))){bool ok=true;for(int y=0;y<n;y++)if(y!=e)for(M S:c.E[y])if(s.inside(S,T))ok=false;if(ok)k.push_back(T);}
  if(k.size()&&rnd(5)){M T=k[rnd(k.size())];P.C[v]=T;u|=T&c.J;}}}
string lastWhy;vector<M> lastX;
void solve(const State*P0=0){State P=P0?*P0:init();int it=0;while(1){CHECK(++it<5000,"too many steps");Solver s;s.c=build(P);checkCommits(s.c);Key k=key(s.c);Out o;try{o=s.run();}catch(Fail&f){f.s+=" [in step, last="+lastWhy+"]";throw;}
  note(s.why);if(rec&&it==1){if(s.why.find("clos")!=string::npos||s.why=="K-arc"||s.why.find("start")!=string::npos){string t="  mix:"+s.why;set<string>q(ev.begin(),ev.end());for(auto&x:q)if(x[0]==' ')t+="|"+x.substr(2);ev.push_back(t);}rec=false;}lastWhy=s.why;if(o.split){if(!efx(o.X)&&getenv("DBG")){printf("J=%llx\n",s.c.J);for(int i=0;i<n;i++)printf("agent %d base %llx bundle %llx fr%d S%d Q%d soft%d lazy%d arc x=%d T=%llx D=%llx\n",i,s.c.P.B[i],o.X[i],s.c.frozen[i],s.c.inS[i],s.c.inQ[i],s.c.soft[i],s.c.lazy[i],s.arc[i].x,s.arc[i].T,s.arc[i].D);}CHECK(efx(o.X),"split is not EFX0: "+s.why);lastX=o.X;return;}
  Ctx d;try{d=build(o.P);}catch(Fail&f){f.s+=" after "+s.why;throw;}Key k2=key(d);if(k2[0]>k[0]||(k2[0]==k[0]&&k2[1]>k[1])){o.P.C.clear();}
  else{try{checkCommits(d);}catch(Fail&f){f.s+=" after "+s.why;throw;}}
  if(!(k2>k)){string t="no increase after "+s.why+":";for(int i=0;i<4;i++)t+=" "+to_string(k2[i]-k[i]);fail(t);}
  P=o.P;}}
void pr(){printf("inst %d %d\n",n,m);for(int i=0;i<n;i++){printf("%d",A[i].k);for(int j=0;j<A[i].k;j++)printf(" %d %lld",A[i].g[j],A[i].v[j]);puts("");}}
map<string,ll> fails;ll nf=0,ni=0;
void attempt(int reps){ni++;for(int r=0;r<reps;r++){if(!initInst())return;try{solve();}catch(Fail&f){nf++;string t=f.s;if(fails[t]++<1&&fails.size()<30){printf("FAIL %s\n",t.c_str());pr();fflush(stdout);}return;}}}
void genAgent(int i,int kind){ // kind 0 any,1 mild,2 light non-mild,3 mild light
 while(1){for(int g=0;g<m;g++)V[i][g]=0;int k=rnd(6)?4:3;if(kind)k=4;vector<int>p(m);iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),rng);ll v[4];int hi=rnd(2)?12:40;for(int j=0;j<k;j++)v[j]=1+rnd(hi);sort(v,v+k,greater<ll>());ll d=k==4?v[3]:0;ll a=v[0],b=v[1],c=v[2];if(a>=b+c+d)continue;if((kind==1||kind==3)&&!(b<c+d&&c+d<a))continue;if(kind==3&&a<=b+c)continue;if(kind==2&&!(b>c+d&&a>b+c))continue;for(int j=0;j<k;j++)V[i][p[j]]=v[j];return;}}
// planted states: a cycle (or path) of nodes with legs of all kinds over a small common pile
bool plant(State&P,int maxp){int p=1+rnd(maxp);int ng=0,na=0;auto G=[&]{return ng++;};struct Ro{int a,b,c,d;int cls;M base;};vector<Ro>r;vector<int>pile;int pl=1+rnd(4);
 vector<int>t(p);for(int&x:t)x=G();for(int i=0;i<pl;i++)pile.push_back(G());vector<int>bz(p,-1),kz(p,-1),used;struct Nd{int b,c,d;bool lz;};vector<Nd>nd(p);
 for(int i=0;i<p;i++){nd[i].lz=rnd(3)>0;if(nd[i].lz){nd[i].c=G();nd[i].d=G();nd[i].b=-1;}else{nd[i].b=G();nd[i].c=nd[i].d=-1;}}
 vector<int>anyg=pile;for(auto&q:nd){if(q.lz){anyg.push_back(q.c);anyg.push_back(q.d);}else anyg.push_back(q.b);}
 auto P1=[&]{return pile[rnd(pile.size())];};auto Z=[&](int g){return 1ull<<g;};int extraT=0;(void)extraT;
 auto pickNode=[&](int i){return nd[i].lz?(rnd(2)?nd[i].c:nd[i].d):nd[i].b;};
 for(int i=0;i<p;i++){int j=(i+1)%p;int ty=rnd(10);int from=pickNode(i);
  for(int lp=0;lp<3;lp++){if(ty<4){// X: frozen x, then S agent
     int ax=G(),u=G();Ro x{ax,-1,-1,-1,rnd(2)?2:0,Z(ax)};int h=from,g=P1(),g2=P1();if(rnd(3)==0&&lp==0&&nd[i].lz)g=nd[i].c+nd[i].d-from;if(rnd(2)){x.b=h;x.c=g;x.d=g2;}else{x.b=g;x.c=h;x.d=g2;}if(rnd(4)==0)x.d=-1;r.push_back(x);
     Ro o{ax,u,rnd(3)?P1():G(),rnd(2)?P1():-1,0,Z(u)};r.push_back(o);anyg.push_back(u);from=u;ty=rnd(2)?rnd(4):9;}
   else if(ty<7){// landing on a soft agent with its own top
     int tt=rnd(3)?G():t[rnd(p)];int b=G();bool nw=tt>=p;Ro s{tt,b,-1,-1,1,Z(b)};int g=P1();if(rnd(2)){s.c=from;s.d=g;}else{s.c=g;s.d=from;}r.push_back(s);if(nw){Ro z{tt,rnd(3)?anyg[rnd(anyg.size())]:G(),P1(),rnd(2)?P1():G(),1,Z(tt)};r.push_back(z);}anyg.push_back(b);from=b;ty=rnd(3)?9:4;}
   else break;}
  bz[j]=from;}
 for(int j=0;j<p;j++){int c1=P1(),d1=rnd(3)?P1():anyg[rnd(anyg.size())];if(rnd(3)==0){c1=anyg[rnd(anyg.size())];}Ro z{t[j],bz[j],c1,d1,rnd(3)?3:1,Z(t[j])};r.push_back(z);
  Ro v{t[j],nd[j].b,nd[j].c,nd[j].d,1,0};if(nd[j].lz){v.b=rnd(2)?anyg[rnd(anyg.size())]:t[rnd(p)];if(rnd(3)==0)v.b=G();v.base=Z(v.c)|Z(v.d);}else{v.c=anyg[rnd(anyg.size())];v.d=anyg[rnd(anyg.size())];v.base=Z(v.b);}r.push_back(v);}
 // a free agent that owns goods not yet in a base may be missing: they are in the pile
 n=r.size();m=ng;if(n>20||m>60)return false;memset(V,0,sizeof V);P.B.assign(n,0);P.C.clear();
 for(int i=0;i<n;i++){Ro&q=r[i];int g[4]={q.a,q.b,q.c,q.d};int k=q.d<0?3:4;for(int x=0;x<k;x++){if(g[x]<0)return false;for(int y=0;y<x;y++)if(g[x]==g[y])return false;}
  ll v[4]={0,0,0,0};bool ok=false;for(int tr=0;tr<200&&!ok;tr++){int hi=rnd(2)?40:400;for(int j=0;j<k;j++)v[j]=1+rnd(hi);sort(v,v+k,greater<ll>());ll d=k==4?v[3]:0,a=v[0],b=v[1],c=v[2];if(a>=b+c+d)continue;int cl=k==3?0:q.cls;if((cl==1||cl==3)&&!(b<c+d&&c+d<a))continue;if(cl==3&&a<=b+c)continue;if(cl==2&&a<=b+c)continue;ok=true;}if(!ok)return false;
  for(int x=0;x<k;x++)V[i][g[x]]=v[x];P.B[i]=q.base;}
 return true;}
struct Item{int n,m;vector<array<ll,64>>v;State P;};
bool mutate(State&P){int k=1+rnd(3);
 if(rnd(5)==0){ // the edge at the top of one agent becomes the base of a lazy agent and one good of J
  M u=0;for(M b:P.B)u|=b;vector<int>lz,tp,fr;for(int i=0;i<n;i++){vector<pair<ll,int>>o;for(int g=0;g<m;g++)if(V[i][g])o.push_back({-V[i][g],g});sort(o.begin(),o.end());if(o.size()==4&&P.B[i]==(1ull<<o[2].second|1ull<<o[3].second))lz.push_back(i);if(P.B[i]==1ull<<o[0].second)tp.push_back(i);}for(int g=0;g<m;g++)if(!(u>>g&1))fr.push_back(g);
  if(lz.size()&&tp.size()&&fr.size()){M K=P.B[lz[rnd(lz.size())]];int i=tp[rnd(tp.size())];vector<int>h{fr[rnd(fr.size())]};for(int g=0;g<m;g++)if(K>>g&1)h.push_back(g);shuffle(h.begin()+rnd(2),h.end(),rng);int t=__builtin_ctzll(P.B[i]);if(find(h.begin(),h.end(),t)==h.end()){ll b=4+rnd(20),c=2+rnd(b-3),d=1+rnd(c-1);ll a=b+c+1+rnd(d-1);if(a<b+c+d){for(int g=0;g<m;g++)V[i][g]=0;V[i][t]=a;V[i][h[0]]=b;V[i][h[1]]=c;V[i][h[2]]=d;k--;}}}}
 while(k-->0){int i=rnd(n);vector<int>s;for(int g=0;g<m;g++)if(V[i][g])s.push_back(g);int q=rnd(10);
  if(q<4){V[i][s[rnd(s.size())]]=1+rnd(rnd(2)?40:400);}
  else if(q<7){int g=s[rnd(s.size())],h=rnd(m);if(V[i][h])swap(V[i][g],V[i][h]);else{V[i][h]=V[i][g];V[i][g]=0;if(P.B[i]>>g&1){if(rnd(2)){M u=0;for(M b:P.B)u|=b;if(u>>h&1)return false;P.B[i]^=1ull<<g|1ull<<h;}else return false;}}}
  else if(q==7){vector<int>x;for(int g=0;g<m;g++)x.push_back(g);M u=0;for(int j=0;j<n;j++)if(j!=i)u|=P.B[j];vector<M>c;for(M X=0;X<16;X++){M b=0;for(size_t t=0;t<s.size();t++)if(X>>t&1)b|=1ull<<s[t];if(!(b&u)&&PC(b)<=2)c.push_back(b);}P.B[i]=c[rnd(c.size())];}
  else if(q==8&&n<14){int j=n++;for(int g=0;g<m;g++)V[j][g]=V[i][g];P.B.push_back(0);if(m<40){int g=s[rnd(s.size())];V[j][m]=V[j][g];V[j][g]=0;P.B[j]=1ull<<m;m++;}}
  else if(q==9&&n>2){int j=n-1;for(int g=0;g<m;g++)swap(V[i][g],V[j][g]);swap(P.B[i],P.B[j]);n--;P.B.pop_back();}}
 // drop goods nobody values and that are in no base: they stay as they are (zero valued goods)
 P.C.clear();return true;}
void fuzz(double T,int mp){auto t0=chrono::steady_clock::now();map<string,vector<Item>>pool;map<string,ll>seen;ll first=0;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T){State P;if(pool.empty()||rnd(20)==0){if(!plant(P,mp))continue;}
  else{ll best=-1;const vector<Item>*pi=0;int tot=pool.size();auto it=pool.begin();if(rnd(3)){for(auto jt=pool.begin();jt!=pool.end();++jt){ll sc=(ll)(rng()%1000000)/(1+seen[jt->first]);if(sc>=best){best=sc;it=jt;}}}else advance(it,rnd(tot));pi=&it->second;const Item&I=(*pi)[rnd(pi->size())];n=I.n;m=I.m;memset(V,0,sizeof V);for(int i=0;i<n;i++)for(int g=0;g<m;g++)V[i][g]=I.v[i][g];P=I.P;if(!mutate(P))continue;}
  if(!initInst())continue;try{addCommits(P);}catch(Fail&){continue;}ni++;
  for(int r=0;r<2;r++){ev.clear();rec=true;bool bad=false;try{solve(&P);}catch(Fail&f){bad=true;nf++;if(fails[f.s]++<1&&fails.size()<30){printf("FAIL %s\n",f.s.c_str());pr();for(M b:P.B)printf("%llx ",b);puts("");fflush(stdout);}}
   rec=false;set<string>q(ev.begin(),ev.end());first++;for(auto&x:q){if(x[0]!=' ')continue;seen[x]++;auto&v=pool[x];Item I;I.n=n;I.m=m;I.v.resize(n);for(int i=0;i<n;i++)for(int g=0;g<64;g++)I.v[i][g]=V[i][g];I.P=P;if(v.size()<60)v.push_back(I);else if(rnd(4)==0)v[rnd(60)]=I;}
   if(bad)break;}}
 printf("first steps %lld\n",first);vector<pair<ll,string>>w;for(auto&q:seen)w.push_back({q.second,q.first});sort(w.rbegin(),w.rend());for(auto&q:w)printf("  first %10lld %s\n",q.first,q.second.c_str());}
// end to end: any additive integer instance with at most 4 valued goods per agent (ties, zero goods, non-critical agents)
void full(double T,int nmax){auto t0=chrono::steady_clock::now();ll red=0;while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T){int N=1+rnd(nmax),MM=1+rnd(N+7);vector<vector<ll>>W(N,vector<ll>(MM,0));int hi=vector<int>{2,5,12,60}[rnd(4)];
  for(int i=0;i<N;i++){int k=rnd(8)?min(MM,3+rnd(2)):rnd(min(MM,4)+1);for(int j=0;j<k;j++)W[i][rnd(MM)]=1+rnd(hi);if(i&&rnd(3)==0)W[i]=W[rnd(i)];}
  vector<M>X(N,0);vector<int>ag(N);iota(ag.begin(),ag.end(),0);vector<int>gd(MM);iota(gd.begin(),gd.end(),0);int last=-1;bool ch=true;
  while(ch){ch=false;for(size_t q=0;q<ag.size();q++){int i=ag[q];ll s=0,mx=0;int b=-1;for(int g:gd){s+=W[i][g];if(W[i][g]>mx){mx=W[i][g];b=g;}}if(2*mx>=s){if(b>=0){X[i]=1ull<<b;gd.erase(find(gd.begin(),gd.end(),b));}ag.erase(ag.begin()+q);last=i;ch=true;red++;break;}}}
  ni++;try{if(ag.empty()){for(int g:gd)X[last]|=1ull<<g;}else{n=ag.size();m=gd.size();memset(V,0,sizeof V);for(int i=0;i<n;i++){int r=0;for(int g=0;g<m;g++)if(W[ag[i]][gd[g]])V[i][g]=16*W[ag[i]][gd[g]]+(1<<r++);}CHECK(initInst(),"reduction left a non-critical agent");solve();for(int i=0;i<n;i++)for(int g=0;g<m;g++)if(lastX[i]>>g&1)X[ag[i]]|=1ull<<gd[g];}
   n=N;m=MM;memset(V,0,sizeof V);for(int i=0;i<N;i++){A[i].R=0;for(int g=0;g<MM;g++){V[i][g]=W[i][g];if(W[i][g])A[i].R|=1ull<<g;}}CHECK(efx(X),"end to end: not EFX0");}catch(Fail&f){nf++;fails[f.s]++;}}
 printf("agents removed by the reduction %lld\n",red);}
int main(int ac,char**av){string md=av[1];if(md=="file"){rng.seed(ac>3?atoi(av[3]):1);int reps=ac>2?atoi(av[2]):5;string line;ll skip=0;while(getline(cin,line)){if(line.empty()||line[0]=='#')continue;stringstream ss(line);string nm;if(!(ss>>nm>>n>>m))continue;static ll W[24][64];memset(W,0,sizeof W);bool ok=true;for(int i=0;i<n;i++){int k;if(!(ss>>k)){ok=false;break;}for(int j=0;j<k;j++){int g;ll v;ss>>g>>v;W[i][g]=v;}}if(!ok){skip++;continue;}
   // ties are broken by small random changes, a new choice for every repetition
   for(int r=0;r<reps;r++){for(int i=0;i<n;i++)for(int g=0;g<m;g++)V[i][g]=W[i][g]?W[i][g]*100000+rng()%4096:0;if(initInst())attempt(1);else skip++;}}printf("skipped %lld\n",skip);}
 else if(md=="fuzz"){rng.seed(atoi(av[4]));fuzz(atof(av[3]),atoi(av[2]));}
 else if(md=="f1"){ // PRE_OPEN_VERDICT.md, F1. With -DBROKEN=9 Lemma 6.4 is used as it was stated first
  n=4;m=8;int W[4][4][2]={{{0,13},{4,6},{5,5},{6,4}},{{0,18},{5,12},{1,11},{2,3}},{{3,59},{1,37},{6,33},{5,19}},{{3,11},{7,5},{6,4},{5,3}}};memset(V,0,sizeof V);for(int i=0;i<4;i++)for(auto&q:W[i])V[i][q[0]]=q[1];
  rng.seed(1);for(int r=0;r<1000;r++){State P;P.B={1,6,8,96};P.C[3]=112;ni++;CHECK(initInst(),"f1");try{solve(&P);}catch(Fail&f){nf++;fails[f.s]++;}}}
 else if(md=="full"){rng.seed(atoi(av[4]));full(atof(av[3]),atoi(av[2]));}
 else if(md=="plant"){int mp=atoi(av[2]);double T=atof(av[3]);rng.seed(atoi(av[4]));auto t0=chrono::steady_clock::now();ll tries=0;
  while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T){State P;tries++;if(!plant(P,mp)||!initInst())continue;try{addCommits(P);}catch(Fail&){continue;}ni++;
   for(int r=0;r<3;r++)try{solve(&P);}catch(Fail&f){nf++;if(fails[f.s]++<1&&fails.size()<30){printf("FAIL %s\n",f.s.c_str());pr();for(M b:P.B)printf("%llx ",b);puts("");fflush(stdout);}break;}}printf("tries %lld\n",tries);}
 else{int mode=atoi(av[2]),n0=atoi(av[3]),n1=atoi(av[4]),mx=atoi(av[5]);double T=atof(av[6]);rng.seed(atoi(av[7]));auto t0=chrono::steady_clock::now();
  while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T){n=n0+rnd(n1-n0+1);m=n+1+rnd(mx);if(m<5)m=5;memset(V,0,sizeof V);
   for(int i=0;i<n;i++){int k=0;if(mode==1)k=rnd(5)?1+2*rnd(2):0;if(mode==2)k=rnd(4);if(mode==3)k=1+rnd(3);genAgent(i,k);
     if(i&&mode&&rnd(2)){int j=rnd(i);int r=rnd(3);if(r==0){for(int g=0;g<m;g++)V[i][g]=V[j][g];}else if(r==1){// share the top
        int gi=0,gj=0;for(int g=0;g<m;g++){if(V[i][g]>V[i][gi])gi=g;if(V[j][g]>V[j][gj])gj=g;}swap(V[i][gi],V[i][gj]);}
        else{for(int g=0;g<m;g++)V[i][g]=V[j][g];int g=rnd(m),h=rnd(m);swap(V[i][g],V[i][h]);}}}
   attempt(2);}}
 printf("instances %lld failures %lld\n",ni,nf);for(auto&q:fails)printf("  F %8lld %s\n",q.second,q.first.c_str());for(auto&q:cnt)printf("  %10lld %s\n",q.second,q.first.c_str());}
