#define main oldmain
#include "core4.cpp"
#undef main
int main(){
 for(vector<int>d:vector<vector<int>>{{2,2,2,3},{2,2,2,4},{3,3,3},{3,3,4},{3,4,4},{4,4,4}}){
  n=accumulate(d.begin(),d.end(),0)-(int)d.size();int N=1;for(int a:d)N*=a;
  vector<int> ms(N);vector<U> pred(N);for(int j=0;j<N;j++){int x=j,step=1,shift=0;for(int a:d){int y=x%a;x/=a;if(y){ms[j]|=1<<(shift+y-1);pred[j]|=1ULL<<(j-step);}shift+=a-1;step*=a;}}
  int minR=N+1,minrank=N;U minmask=0;long long counts[65]={},defs[65]={};vector<int> f;
  function<void(int,U)> go=[&](int j,U mask){if(j==N){int R=f.size();counts[R]++;if(R<25)return;int r=rnk(f,17897+n);if(r<R)r=max(r,rnk(f,43363+n));if(r<R)r=max(r,rnk(f,29573+n));if(r<R){defs[R]++;if(R<minR){minR=R;minmask=mask;minrank=r;}}return;}
    go(j+1,mask);
    if((int)f.size()<minR&&(pred[j]&mask)==pred[j]){f.push_back(ms[j]);go(j+1,mask|(1ULL<<j));f.pop_back();}
  };go(0,0);
  cout<<"D";for(int a:d)cout<<" "<<a;cout<<" min "<<minR<<" rank "<<minrank<<" cells";for(int j=0;j<N;j++)if(minmask>>j&1)cout<<" "<<j;cout<<" counts";for(int j=0;j<=min(N,minR);j++)if(counts[j])cout<<" "<<j<<":"<<counts[j]<<":"<<defs[j];cout<<endl;
 }
}
