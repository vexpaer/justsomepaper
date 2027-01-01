#define main oldmain
#include "core4.cpp"
#undef main
int main(){string s;int total=0,bad=0;while(getline(cin,s)){istringstream is(s);string a,b,c,d,e;is>>a>>b>>c>>d>>e;n=stoi(b.substr(2));if(n<6||c!="R=26")continue;vector<int> f;int x;while(is>>x)f.push_back(x);set<int>S(f.begin(),f.end());for(int m=0;m<(1<<n);m++){if(S.count(m))continue;bool ok=true;for(int j=0;j<n;j++)if((m>>j&1)&&!S.count(m^(1<<j)))ok=false;if(!ok)continue;total++;f.push_back(m);int r=rnk(f,17897+n);if(r<26)r=max(r,rnk(f,43363+n));if(r<26)r=max(r,rnk(f,29573+n));if(r<26){bad++;cout<<n<<" "<<m<<" "<<r<<endl;}f.pop_back();}}
cout<<"extensions "<<total<<" bad "<<bad<<endl;}
