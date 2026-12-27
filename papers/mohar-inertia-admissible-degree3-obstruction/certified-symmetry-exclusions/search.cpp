#include <bits/stdc++.h>
using namespace std;
struct Lit {int v,w,val;};
ofstream cert;int n,m;vector<vector<Lit>> R;vector<int> rhs, mx,assignments, trail;vector<vector<pair<int,Lit>>> I;long long nodes=0,limit=10000000,propagated=0,conflicts=0;bool timed=false;
bool setv(int v,int x,deque<int>& Q){if(assignments[v]>=0)return assignments[v]==x;assignments[v]=x;trail.push_back(v);for(auto [r,l]:I[v])if(x!=l.val){mx[r]-=l.w;Q.push_back(r);}return true;}
void rewind(int t){while((int)trail.size()>t){int v=trail.back();trail.pop_back();int x=assignments[v];for(auto [r,l]:I[v])if(x!=l.val)mx[r]+=l.w;assignments[v]=-1;}}
bool prop(deque<int>&Q){while(!Q.empty()){int r=Q.front();Q.pop_front();int sl=mx[r]-rhs[r];if(sl<0){conflicts++;return false;}for(auto l:R[r]){if(l.w<=sl)break;if(assignments[l.v]<0){if(!setv(l.v,l.val,Q)){conflicts++;return false;}propagated++;}}}return true;}
bool solve(){if(++nodes>limit){timed=true;return false;}
 vector<double> score(n,0),dir(n,0);bool sat=true;
 for(int r=0;r<m;r++){int lo=0;for(auto l:R[r])if(assignments[l.v]==l.val)lo+=l.w; if(lo>=rhs[r])continue; sat=false;double denom=1.0+mx[r]-rhs[r];for(auto l:R[r])if(assignments[l.v]<0){double a=l.w/denom;score[l.v]+=a*a;dir[l.v]+=(l.val==1?a:-a);}}
 if(sat)return true;
 int v=max_element(score.begin(),score.end())-score.begin();if(assignments[v]>=0||score[v]<=0)abort();
 int pref=dir[v]>0, t=trail.size(); if(cert)cert<<v<<" "<<pref<<"\n";
 for(int k=0;k<2;k++){deque<int>Q;if(setv(v,pref^k,Q)&&prop(Q)){if(solve())return true;}else if(cert)cert<<"X\n";rewind(t);if(timed)return false;}return false;
}
int main(int argc,char**argv){if(argc>1)limit=atoll(argv[1]);if(argc>2)cert.open(argv[2]);cin>>n>>m;R.resize(m);rhs.resize(m);mx.resize(m);I.resize(n);assignments.assign(n,-1);for(int r=0;r<m;r++){cin>>rhs[r];for(int j=0;j<n;j++){int w;cin>>w;if(w){Lit l{j,abs(w),w>0};R[r].push_back(l);I[j].push_back({r,l});mx[r]+=abs(w);if(w<0)rhs[r]+=abs(w);}}sort(R[r].begin(),R[r].end(),[](auto a,auto b){return a.w>b.w;});}deque<int>Q;for(int r=0;r<m;r++)Q.push_back(r);bool p=prop(Q);if(!p&&cert)cert<<"X\n";bool sat=p&&solve();cout<<(sat?"SAT":timed?"LIMIT":"UNSAT")<<" nodes="<<nodes<<" prop="<<propagated<<" conflicts="<<conflicts;if(sat){cout<<" model=";for(int v:assignments)cout<<(v==1?1:0);}cout<<endl;}
