// multiset-search.cpp: endpoint ETFs (N = d^2-d+1 vectors in C^d) whose flat-basis entries are
// m-th roots of unity. (First program. The result for m = 360 was obtained with this version; those
// for m <= 240 with earlier versions that stored exponents as unsigned char, valid for m <= 255.)
// S = { s in Z_m^d / Z_m*1 : |sum_a zeta^{s_a}|^2 = d-1 }, enumerated through sorted multisets
// 0 = e_0 <= ... <= e_{d-1} < m whose last cyclic gap m - e_{d-1} is the largest; membership is
// screened in floating point and decided exactly by reduction modulo the cyclotomic polynomial Phi_m.
// usage: multiset-search d m donefile [worker nworkers] [maxsol]
//        multiset-search d m enum w nw outfile   (split enumeration of orbit representatives)
// The search mode loads representatives from reps/d<d>_m<m>.txt if it exists
// (the enumeration parts concatenated, each ending with END).
// For each orbit representative r of S under Sym(d) x (Z/m)^*:
//   (1) V(r) = {s in S \ {r} : s - r in S}, graph "difference in S", its (N-3)-core.
//       If it is empty, no ETF contains 0 and r.
//   (2) Otherwise: restriction to orbits >= that of r (minimal-orbit normalization) and a bitset
//       clique search; every solution is tested for being a subgroup.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll; typedef unsigned long long ull;
int d,m,n,N; vector<ll> phi; int deg; vector<int> units;
vector<ll> polydiv_exact(vector<ll> a,const vector<ll>&b){int da=a.size()-1,db=b.size()-1;vector<ll> q(da-db+1,0);for(int i=da;i>=db;i--){ll c=a[i];q[i-db]=c;for(int j=0;j<=db;j++)a[i-db+j]-=c*b[j];}return q;}
map<int,vector<ll>> cyc; vector<ll> cyclo(int k){if(cyc.count(k))return cyc[k];vector<ll> p(k+1,0);p[0]=-1;p[k]=1;for(int j=1;j<k;j++)if(k%j==0)p=polydiv_exact(p,cyclo(j));return cyc[k]=p;}
bool vanish(const vector<ll>&c){vector<ll> r(c);for(int i=m-1;i>=deg;i--){ll v=r[i];if(!v)continue;for(int j=0;j<=deg;j++)r[i-deg+j]-=v*phi[j];}for(int i=0;i<deg;i++)if(r[i])return false;return true;}
ll pw[16];
inline ll enc(const int*e){ll c=0;for(int a=d-1;a>=1;a--)c=c*m+((e[a]-e[0])%m+m)%m;return c;}
inline void dec(ll c,int*e){e[0]=0;for(int a=1;a<d;a++){e[a]=c%m;c/=m;}}
ll canon(const int*e){ll best=LLONG_MAX;int f[16];for(int k:units)for(int z=0;z<d;z++){for(int a=0;a<d;a++)f[a]=((ll)k*(e[a]-e[z])%m+m)%m;sort(f,f+d);ll c=0;for(int a=d-1;a>=1;a--)c=c*m+f[a];if(c<best)best=c;}return best;}
// hash set code -> orbit id
struct HS{ vector<ll> key; vector<int> val; ull mask;
  void init(size_t n){size_t s=1;while(s<2*n+16)s<<=1;key.assign(s,-1);val.assign(s,-1);mask=s-1;}
  inline ull h(ll k)const{ull x=(ull)k*0x9E3779B97F4A7C15ULL;return (x^(x>>29));}
  void put(ll k,int v){ull i=h(k)&mask;while(key[i]!=-1&&key[i]!=k)i=(i+1)&mask;key[i]=k;val[i]=v;}
  inline int get(ll k)const{ull i=h(k)&mask;while(true){if(key[i]==k)return val[i];if(key[i]==-1)return -1;i=(i+1)&mask;}}
} H;
vector<ll> Sc; vector<int> So; vector<ll> reps; vector<int> osz;
vector<array<unsigned short,16>> Se;
inline ll subc(const unsigned short*a,const unsigned short*b){ll c=0;for(int i=d-1;i>=1;i--){int x=a[i]-b[i];if(x<0)x+=m;c=c*m+x;}return c;}
// clique
int K,W; vector<vector<ull>> adj; ll nodes=0,solcount=0; vector<int> cur; vector<vector<int>> sols; int maxsol=100000;
void expand(vector<ull>&P,int need){nodes++;if(need==0){solcount++;if((int)sols.size()<maxsol)sols.push_back(cur);return;}
  int cnt=0;for(auto w:P)cnt+=__builtin_popcountll(w);if(cnt<need)return;
  {vector<ull> Q(P);int colors=0;while(true){bool any=false;for(auto w:Q)if(w){any=true;break;}if(!any)break;colors++;if(colors>=need)break;vector<ull> R(Q);while(true){int v=-1;for(int i=0;i<W;i++)if(R[i]){v=i*64+__builtin_ctzll(R[i]);break;}if(v<0)break;R[v>>6]&=~(1ULL<<(v&63));Q[v>>6]&=~(1ULL<<(v&63));for(int i=0;i<W;i++)R[i]&=~adj[v][i];}}if(colors<need)return;}
  while(true){int c2=0;for(auto w:P)c2+=__builtin_popcountll(w);if(c2<need)return;int v=-1;for(int i=0;i<W;i++)if(P[i]){v=i*64+__builtin_ctzll(P[i]);break;}
    P[v>>6]&=~(1ULL<<(v&63));vector<ull> P2(W);for(int i=0;i<W;i++)P2[i]=P[i]&adj[v][i];cur.push_back(v);expand(P2,need-1);cur.pop_back();}}
// core of graph on vertex list (indices into S) with edge = diff in S and (if minord>=0) orbit>=minord
int lastmaxdeg=0;
vector<double> gcs,gsn;
inline bool nearS(const unsigned short*a,const unsigned short*b){double re=0,im=0;for(int i=0;i<d;i++){int x=a[i]-b[i];if(x<0)x+=m;re+=gcs[x];im+=gsn[x];}return fabs(re*re+im*im-n)<1e-3;}
int corecount(const vector<int>&V,int minord,vector<int>&keep,vector<vector<int>>&nb){
  int nv=V.size(); nb.assign(nv,{});
  for(int a=0;a<nv;a++)for(int b=a+1;b<nv;b++){if(!nearS(Se[V[a]].data(),Se[V[b]].data()))continue;int o=H.get(subc(Se[V[a]].data(),Se[V[b]].data()));if(o>=0&&o>=minord){nb[a].push_back(b);nb[b].push_back(a);}}
  vector<int> dg(nv),al(nv,1);deque<int>q;lastmaxdeg=0;for(int a=0;a<nv;a++){dg[a]=nb[a].size();lastmaxdeg=max(lastmaxdeg,dg[a]);if(dg[a]<K-1){al[a]=0;q.push_back(a);}}
  while(!q.empty()){int a=q.front();q.pop_front();for(int b:nb[a])if(al[b]){if(--dg[b]<K-1){al[b]=0;q.push_back(b);}}}
  keep.clear();for(int a=0;a<nv;a++)if(al[a])keep.push_back(a);return keep.size();}
int main(int argc,char**argv){
  d=atoi(argv[1]);m=atoi(argv[2]);string donef=argv[3];int wk=0,nw=1;if(argc>5){wk=atoi(argv[4]);nw=atoi(argv[5]);}if(argc>6)maxsol=atoi(argv[6]);
  n=d-1;N=d*d-d+1;K=N-2;phi=cyclo(m);deg=phi.size()-1;for(int k=1;k<m;k++)if(__gcd(k,m)==1)units.push_back(k);
  auto T0=chrono::steady_clock::now(); auto el=[&](){return chrono::duration<double>(chrono::steady_clock::now()-T0).count();};
  vector<double> cs(m),sn(m);for(int k=0;k<m;k++){cs[k]=cos(2*M_PI*k/m);sn[k]=sin(2*M_PI*k/m);} gcs=cs; gsn=sn;
  // enumerate sorted multisets 0=e0<=e1<=...<=e_{d-1}<m
  bool enumMode = string(argv[3])=="enum"; int ew=0,enw=1; string eout; if(enumMode){ew=atoi(argv[4]);enw=atoi(argv[5]);eout=argv[6];}
  vector<ll> repl; bool loaded=false;
  if(!enumMode){ char fn[256]; sprintf(fn,"reps/d%d_m%d.txt",d,m); FILE*f=fopen(fn,"r"); if(f){ char buf[256]; int ends=0; while(fgets(buf,256,f)){ if(!strncmp(buf,"END",3)){ends++;continue;} if(buf[0]=='#')continue; repl.push_back(atoll(buf)); } fclose(f); loaded=true; fprintf(stderr,"loaded %zu reps from %s (%d END)\n",repl.size(),fn,ends); sort(repl.begin(),repl.end()); repl.erase(unique(repl.begin(),repl.end()),repl.end()); } }
  ll nfo=0; double minfo=1e9; if(!loaded){int e[16];e[0]=0;vector<ll> c(m);ll tested=0; ll split=0;
    set<ll> repset;
    // leaf test for a complete multiset in e[0..d-1]
    auto leaf=[&](double re,double im){tested++;double v=re*re+im*im;if(fabs(v-n)>1e-3)return;fill(c.begin(),c.end(),0);c[0]=1;for(int x=0;x<d;x++)for(int y=0;y<d;y++)if(x!=y)c[((e[x]-e[y])%m+m)%m]++;
        if(!vanish(c)){nfo++;if(fabs(v-n)<minfo)minfo=fabs(v-n);return;} repset.insert(canon(e));};
    // multisets 0=e0<=...<=e_{d-1}, with the cyclic gap m-e_{d-1} the largest (every orbit has such a member)
    function<void(int,double,double,int)> rec=[&](int a,double re,double im,int g){
      if(a==3 && enw>1){ if((split++)%enw!=ew) return; }
      double R=sqrt(re*re+im*im); int rem=d-a; double sq=sqrt((double)n);
      if(R>sq+rem+1e-9 || R<sq-rem-1e-9) return;
      if(a==d-1){ // last coordinate: |P+z|^2=n  <=> cos(theta-argP) = (n-1-R^2)/(2R)
        if(R<1e-12){ // need n==1, never for d>=3
          return; }
        double cc=(n-1-R*R)/(2*R); if(cc>1+1e-9||cc<-1-1e-9) return; if(cc>1)cc=1; if(cc<-1)cc=-1;
        double ap=atan2(im,re), ac=acos(cc); int cand[2]; for(int t=0;t<2;t++){ double th=ap+(t?-ac:ac); long long v=llround(th*m/(2*M_PI)); v%=m; if(v<0)v+=m; cand[t]=v; }
        int nc=(cand[0]==cand[1])?1:2;
        for(int t=0;t<nc;t++){ int v=cand[t]; if(v<e[a-1]) continue; int gap=v-e[a-1]; int ng=max(g,gap); if(ng>m-v) continue; e[a]=v; leaf(re+cs[v],im+sn[v]); }
        return; }
      for(int v=e[a-1];v<m;v++){ int gap=v-e[a-1]; if(gap>m-v) break; if(g>m-v) break; e[a]=v; rec(a+1,re+cs[v],im+sn[v],max(g,gap)); } };
    rec(1,1.0,0.0,0); repl.assign(repset.begin(),repset.end()); fprintf(stderr,"multisets tested %lld, orbit reps %zu, float-near-but-not-exact %lld (min dev %.3g) (%.1fs)\n",tested,repl.size(),nfo,minfo,el());}
  if(enumMode){ FILE*f=fopen(eout.c_str(),"w"); fprintf(f,"# d=%d m=%d part %d/%d\n",d,m,ew,enw); for(ll r:repl) fprintf(f,"%lld\n",r); fprintf(f,"END\n"); fclose(f); return 0; }
  // expand orbits
  vector<pair<ll,int>> all; vector<int> sizes(repl.size());
  for(size_t i=0;i<repl.size();i++){int e[16];dec(repl[i],e);vector<ll> orb;int f[16];
    for(int k:units){for(int a=0;a<d;a++)f[a]=(ll)k*e[a]%m;sort(f,f+d);do{orb.push_back(enc(f));}while(next_permutation(f,f+d));}
    sort(orb.begin(),orb.end());orb.erase(unique(orb.begin(),orb.end()),orb.end());sizes[i]=orb.size();for(ll x:orb)all.push_back({x,(int)i});}
  // renumber orbits by size ascending (stable)
  int R=repl.size();vector<int> perm(R);iota(perm.begin(),perm.end(),0);stable_sort(perm.begin(),perm.end(),[&](int a,int b){return sizes[a]<sizes[b];});
  vector<int> inv(R);for(int i=0;i<R;i++)inv[perm[i]]=i;for(int i=0;i<R;i++){reps.push_back(repl[perm[i]]);osz.push_back(sizes[perm[i]]);}
  H.init(all.size());Sc.resize(all.size());So.resize(all.size());Se.resize(all.size());
  for(size_t j=0;j<all.size();j++){Sc[j]=all[j].first;So[j]=inv[all[j].second];H.put(Sc[j],So[j]);int e[16];dec(Sc[j],e);for(int a=0;a<d;a++)Se[j][a]=e[a];}
  all.clear();all.shrink_to_fit();
  printf("d=%d m=%d |S|=%zu orbits=%d (%.1fs)\n",d,m,Sc.size(),R,el());
  if(wk==0)for(int i=0;i<R;i++){int e[16];dec(reps[i],e);printf("orbit %d size %d rep (",i,osz[i]);for(int a=0;a<d;a++)printf("%d%s",e[a],a+1<d?",":")\n");}
  fflush(stdout);
  set<int> done;{FILE*f=fopen(donef.c_str(),"r");if(f){char buf[512];int a;while(fgets(buf,512,f))if(sscanf(buf,"done %d",&a)==1)done.insert(a);fclose(f);}}
  ll tot=0; int globalmd=0;
  for(int i=0;i<R;i++){ if(i%nw!=wk||done.count(i))continue; double t1=el();
    int e[16];dec(reps[i],e);array<unsigned short,16> re{};for(int a=0;a<d;a++)re[a]=e[a];
    vector<int> V;for(size_t j=0;j<Sc.size();j++){if(Sc[j]==reps[i])continue;if(!nearS(Se[j].data(),re.data()))continue;if(H.get(subc(Se[j].data(),re.data()))>=0)V.push_back(j);}
    vector<int> keep;vector<vector<int>> nb;int nc=corecount(V,-1,keep,nb); int md=lastmaxdeg; globalmd=max(globalmd,md);
    ll found=0;int groups=0,nong=0;int nc2=-1;
    if(nc>=K){ // restricted search
      vector<int> V2;for(int j:V){if(So[j]<i)continue;if(H.get(subc(Se[j].data(),re.data()))<i)continue;V2.push_back(j);}
      nc2=corecount(V2,i,keep,nb);
      if(nc2>=K){int nk=keep.size();vector<int> idx(V2.size(),-1);for(int a=0;a<nk;a++)idx[keep[a]]=a;W=(nk+63)/64;adj.assign(nk,vector<ull>(W,0));
        for(int a=0;a<nk;a++)for(int b:nb[keep[a]])if(idx[b]>=0)adj[a][idx[b]>>6]|=1ULL<<(idx[b]&63);
        vector<ull> P(W,0);for(int a=0;a<nk;a++)P[a>>6]|=1ULL<<(a&63);sols.clear();ll s0=solcount;expand(P,K);found=solcount-s0;
        for(auto&sol:sols){vector<int> X;X.push_back(-1);X.push_back(-2);for(int v:sol)X.push_back(V2[keep[v]]);
          // group test: for x,y in X, x+y in X. represent as exponent arrays
          vector<array<unsigned short,16>> XE;array<unsigned short,16> z{};XE.push_back(z);XE.push_back(re);for(size_t t=2;t<X.size();t++)XE.push_back(Se[X[t]]);
          set<ll> codes;for(auto&x:XE)codes.insert(subc(x.data(),z.data()));bool g=true;
          for(auto&x:XE){for(auto&y:XE){array<unsigned short,16> s{};for(int a=0;a<d;a++)s[a]=(x[a]+y[a])%m;if(!codes.count(subc(s.data(),z.data()))){g=false;break;}}if(!g)break;}
          if(g)groups++;else{nong++;printf("NONGROUP orbit %d:",i);for(auto&x:XE){printf(" (");for(int a=0;a<d;a++)printf("%d%s",x[a],a+1<d?",":")");}printf("\n");}
          if(groups==1&&g){printf("  example group X at orbit %d:",i);for(auto&x:XE){printf(" (");for(int a=0;a<d;a++)printf("%d%s",x[a],a+1<d?",":")");}printf("\n");}}}}
    tot+=found;double sec=el()-t1;
    printf("rep %d: V=%zu maxdeg=%d core=%d restrictedcore=%d sols=%lld groups=%d nongroups=%d %.2fs\n",i,V.size(),md,nc,nc2,found,groups,nong,sec);fflush(stdout);
    FILE*f=fopen(donef.c_str(),"a");fprintf(f,"done %d V=%zu core=%d rcore=%d sols=%lld groups=%d nongroups=%d %.2fs\n",i,V.size(),nc,nc2,found,groups,nong,sec);fclose(f);}
  printf("TOTAL worker %d/%d d=%d m=%d |S|=%zu orbits=%d sols=%lld maxdeg=%d time=%.1fs\n",wk,nw,d,m,Sc.size(),R,tot,globalmd,el());}
