#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
const int p=19,k=6;
int mod(int x){return (x%p+p)%p;}
int inv(int x){x=mod(x);for(int a=1;a<p;a++)if(mod(a*x)==1)return a;return 0;}
using Set=array<int,k>;
struct Shape{Set J,di;bool valid[p][p];array<int,k> row[p][p];};
int main(){
 set<unsigned> masks; Set s{};long long subsets=0;
 auto rec=[&](auto&& rec,int t,int u)->void{
  if(t<k){for(int i=u;i<=p-(k-t);i++){s[t]=i;rec(rec,t+1,i+1);}return;}
  ++subsets;unsigned best=(1u<<p)-1;
  for(int i:s)for(int j:s)if(i!=j){unsigned b=0;for(int x:s)b|=1u<<mod((x-i)*inv(j-i));best=min(best,b);}
  masks.insert(best);
 };rec(rec,0,0);if(subsets!=27132||masks.size()!=86)return 1;
 vector<Shape> sh;
 int row_shapes=0,maxrows=0;
 for(auto mask:masks){Shape x{};int r=0;for(int j=0;j<p;j++)if(mask>>j&1)x.J[r++]=j;
  for(int i=0;i<k;i++){int a=1;for(int j=0;j<k;j++)if(i!=j)a=mod(a*(x.J[i]-x.J[j]));x.di[i]=inv(a);}
  int cnt=0;
  for(int u=0;u<p;u++)for(int v=0;v<p;v++){int total=0,mm=0;for(int j=0;j<k;j++){int z=mod((u*x.J[j]+v)*x.di[j]);x.row[u][v][j]=z;total+=z;mm=max(mm,z);}x.valid[u][v]=total==p&&mm<=k;cnt+=x.valid[u][v];}
  row_shapes+=cnt>0;maxrows=max(maxrows,cnt);sh.push_back(x);
 }
 long long tests=0,allrows=0,validmatrix=0;
 for(auto &I:sh)for(auto &J:sh)for(int a=0;a<p;a++)for(int b=0;b<p;b++)for(int c=0;c<p;c++){
  ++tests;int us[k],vs[k];bool ok=true;
  for(int i=0;i<k;i++){us[i]=mod(b*I.di[i]);vs[i]=mod((a*I.J[i]+c)*I.di[i]);if(!J.valid[us[i]][vs[i]]){ok=false;break;}}
  if(!ok)continue;++allrows;
  for(int j=0;j<k;j++){int total=0;for(int i=0;i<k;i++)total+=J.row[us[i]][vs[i]][j];if(total!=p){ok=false;break;}}
  if(ok){++validmatrix;cerr<<"found "<<a<<","<<b<<","<<c<<endl;}
 }
 cout<<"Subsets "<<subsets<<", affine classes "<<sh.size()<<", row-bearing classes "<<row_shapes<<", max rows "<<maxrows<<"\n";
 cout<<"Affine class pairs "<<sh.size()*sh.size()<<", affine numerator tests "<<tests<<", all rows valid "<<allrows<<", both row/column sums "<<validmatrix<<"\n";
 return validmatrix?2:0;
}
