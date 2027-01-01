#include <bits/stdc++.h>
using namespace std;using U=uint64_t;using B=bitset<512>;
#ifndef FIELD
#define FIELD 256
#endif
#ifndef SEED
#define SEED 20270101
#endif
#ifndef SIZE
#define SIZE 36
#endif
constexpr int R=SIZE,T=(SIZE==36?7:6),K=5,G=35;
static_assert(SIZE==35||SIZE==36);
int n,cols,idx[10][10],dd[10],fr[R],cnt,rank0;
unsigned char mult[256][256],inv[256],sub[256][256],rows[3][512][50],base[50][50];
bool has[50];B vmask[10],up[512];
uint64_t graphs=0,live=0,nodes=0,prune=0,cert=0,leaves=0,extra=0,exceptions=0,fail=0;
void field(){
 if(FIELD!=256){for(int p=2;p*p<=FIELD;p++)if(FIELD%p==0)abort();}
 for(int a=0;a<FIELD;a++)for(int b=0;b<FIELD;b++){int c=0;if(FIELD==256){int x=a,y=b;while(y){if(y&1)c^=x;y>>=1;x<<=1;if(x&256)x^=0x11b;}sub[a][b]=a^b;}else{c=a*b%FIELD;sub[a][b]=(a-b+FIELD)%FIELD;}mult[a][b]=c;if(c==1)inv[a]=b;}
 for(int a=1;a<FIELD;a++)if(!inv[a])abort();
}
void build(){
 for(int k=0;k<3;k++){mt19937 gen(SEED+1009*k+103*n);
  int x[5][10];for(int j=0;j<5;j++)for(int v=0;v<n;v++)x[j][v]=gen()%(FIELD-1)+1;
  for(int f=0;f<(1<<n);f++)for(int j=0;j<5;j++){
   int prod=1;for(int v=0;v<n;v++)if(f>>v&1)prod=mult[prod][x[j][v]];
   rows[k][f][j*(n+1)]=prod;for(int v=0;v<n;v++)rows[k][f][j*(n+1)+1+v]=(f>>v&1)?prod:0;
  }
 }
 for(int f=0;f<(1<<n);f++){
  if(__builtin_popcount((unsigned)f)<3||__builtin_popcount((unsigned)f)>4)continue;
  for(int v=0;v<n;v++)if(f>>v&1)vmask[v].set(f);
  for(int h=0;h<(1<<n);h++)if((h&f)==f&&__builtin_popcount((unsigned)h)<=4)up[f].set(h);
 }
}
int push(int f,int seed=0){
 unsigned char v[50];memcpy(v,rows[seed][f],cols);
 for(int j=0;j<cols;j++)if(v[j]){
  if(has[j]){int x=v[j];for(int k=j;k<cols;k++)v[k]=sub[v[k]][mult[x][base[j][k]]];}
  else{int a=inv[v[j]];for(int k=j;k<cols;k++)base[j][k]=mult[a][v[k]];has[j]=true;rank0++;return j;}
 }
 return -1;
}
void pop(int j){if(j>=0){has[j]=false;rank0--;}}
int alternate(int seed,int target=G){
 unsigned char tmp[R][50];for(int i=0;i<cnt;i++)memcpy(tmp[i],rows[seed][fr[i]],cols);
 int r=0;for(int j=0;j<cols&&r<target;j++){int i=r;while(i<cnt&&!tmp[i][j])i++;if(i==cnt)continue;for(int k=j;k<cols;k++)swap(tmp[i][k],tmp[r][k]);int iv=inv[tmp[r][j]];for(i=r+1;i<cnt;i++)if(tmp[i][j]){int a=mult[tmp[i][j]][iv];for(int k=j;k<cols;k++)tmp[i][k]=sub[tmp[i][k]][mult[a][tmp[r][k]]];}r++;}
 return r;
}
void dfs(B avail,int dc){
 nodes++;int rem=R-cnt;
 if((int)avail.count()<rem){prune++;return;}
 int need=0;
 for(int i=0;i<n;i++)if(dd[i]<T){int a=T-dd[i];need+=a;if(a>rem||a>(int)(avail&vmask[i]).count()){prune++;return;}}
 if(need>4*rem){prune++;return;}
 if(rank0>=G){cert++;return;}
 if(rem==0){
  leaves++;
  if(alternate(1)>=G||alternate(2)>=G){extra++;return;}
  if(n==6){bool present[64]={};for(int i=0;i<cnt;i++)present[fr[i]]=true;
   vector<int> missing;for(int f=0;f<64;f++)if(__builtin_popcount((unsigned)f)==2&&!present[f])missing.push_back(f);
   if(missing.size()==2&&!(missing[0]&missing[1])){
    bool exact=true;int omitted=0;
    for(int f=0;f<64;f++){bool box=(f&missing[0])!=missing[0]&&(f&missing[1])!=missing[1];
      if(present[f]&&!box)exact=false;
      if(box&&!present[f]){omitted++;if(__builtin_popcount((unsigned)f)!=4)exact=false;}
    }
    if(omitted!=36-R)exact=false;
    if(exact && (rank0>=34||alternate(1,34)>=34||alternate(2,34)>=34)){
     // Independently certify each maximal deletion of the complete box.
     if(R==36){int total=0;for(int j=0;j<cnt;j++){int f=fr[j];bool maximal=true;for(int h=0;h<cnt;h++)if(fr[h]!=f&&(fr[h]&f)==f)maximal=false;if(!maximal)continue;
      swap(fr[j],fr[cnt-1]);cnt--;if(alternate(0,34)<34&&alternate(1,34)<34&&alternate(2,34)<34)abort();cnt++;swap(fr[j],fr[cnt-1]);total++;
     }
     if(total!=4)abort();}exceptions++;return;
    }
   }
  }
  fail++;cout<<"FAIL n="<<n<<" rank0="<<rank0<<" faces";for(int i=0;i<cnt;i++)cout<<" "<<fr[i];cout<<endl;return;
 }
 // Choose first topologically by numeric ordering, which is strictly increasing under inclusion.
 int f=avail._Find_first();
 #ifdef DEGREE_ORDER
 if(dc!=3||__builtin_popcount((unsigned)f)==4){int g=f;while(g<512&&__builtin_popcount((unsigned)g)!=3)g=avail._Find_next(g);if(g<512)f=g;}
 #endif
 avail.reset(f);
 int p=push(f);fr[cnt++]=f;for(int j=0;j<n;j++)dd[j]+=(f>>j)&1;
 dfs(avail,__builtin_popcount((unsigned)f));
 for(int j=0;j<n;j++)dd[j]-=(f>>j)&1;cnt--;pop(p);
 dfs(avail&~up[f],dc);
}
void analyze(U g){
 graphs++;
 int e=__builtin_popcountll(g);if(n+1+e>R||n+2*e+4*(R-n-1-e)<T*n)return;
 for(int i=0;i<n;i++){dd[i]=1;for(int j=0;j<n;j++)if(i!=j)dd[i]+=(g>>idx[i][j])&1;if(dd[i]<4)return;}
 B av;
 for(int f=0;f<(1<<n);f++){int w=__builtin_popcount((unsigned)f);if(w!=3&&w!=4)continue;bool ok=true;
 for(int i=0;i<n;i++)if(f>>i&1)for(int j=i+1;j<n;j++)if((f>>j&1)&&!(g>>idx[i][j]&1))ok=false;
 if(ok)av.set(f);}
 if(n+1+e+(int)av.count()<R)return;
 for(int i=0;i<n;i++)if(dd[i]+(int)(av&vmask[i]).count()<T)return;
 live++;cnt=rank0=0;fill(has,has+cols,false);fr[cnt++]=0;push(0);
 for(int i=0;i<n;i++){int f=1<<i;fr[cnt++]=f;push(f);}
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(g>>idx[i][j]&1){int f=(1<<i)|(1<<j);fr[cnt++]=f;push(f);}
 dfs(av,3);
}
int main(int argc,char**argv){n=atoi(argv[1]);cols=5*(n+1);field();build();int q=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)idx[i][j]=idx[j][i]=q++;ifstream in("graphs"+to_string(n)+".txt");U g;while(in>>g){analyze(g);if(fail>20)return 2;}
 cout<<"size="<<R<<" n="<<n<<" field="<<FIELD<<" graphs="<<graphs<<" live="<<live<<" nodes="<<nodes<<" prune="<<prune<<" certified="<<cert<<" terminal="<<leaves<<" extra="<<extra<<" exceptions="<<exceptions<<" fail="<<fail<<endl;return fail!=0;}
