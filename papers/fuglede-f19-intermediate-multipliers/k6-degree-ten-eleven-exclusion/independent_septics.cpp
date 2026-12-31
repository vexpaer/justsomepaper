#include <bits/stdc++.h>
using namespace std;
int main(){constexpr int P=19,N=114;int x[19][8];for(int t=0;t<P;t++){x[t][0]=1;for(int j=1;j<8;j++)x[t][j]=x[t][j-1]*t%P;}
long long total=0;map<int,long long> hist;map<int,set<int>> C0,C2,C4, L;
map<int,set<int>> even0; map<int,set<int>> c2_if4; map<pair<int,int>,int> odd_counts;
for(int a5=0;a5<P;a5++)for(int a4=0;a4<P;a4++){
 int w4[P];for(int t=0;t<P;t++)w4[t]=(x[t][7]+a5*x[t][5]+a4*x[t][4])%P;
 for(int a3=0;a3<P;a3++){
 int w3[P];for(int t=0;t<P;t++)w3[t]=(w4[t]+a3*x[t][3])%P;
 for(int a2=0;a2<P;a2++){
 int w2[P];for(int t=0;t<P;t++)w2[t]=(w3[t]+a2*x[t][2])%P;
 for(int a1=0;a1<P;a1++){
 int w1[P];for(int t=0;t<P;t++)w1[t]=(w2[t]+a1*t)%P;
 for(int a0=0;a0<P;a0++){
 int s=0,sq=0,zr=0;
 for(int t=0;t<P;t++){int v=w1[t]+a0;if(v>=P)v-=P;s+=v;sq+=v*v;zr+=(v==0);}
 total++;
 int diff=N-s;if(diff<0||diff%P||diff/P>zr)continue;
 int ell=diff/P, d=sq+ell*P*P-6*N;if(d<0||d%(2*P))continue;int z=d/(2*P);
 if(z==2||z==3||z==4||z==5||z>=19){hist[z]++;C0[z].insert(a0);C2[z].insert(a2);C4[z].insert(a4);L[z].insert(ell);if(a4==0)c2_if4[z].insert(a2);if(a2==0&&a4==0){even0[z].insert(a0);odd_counts[{z,a0}]++;}}
 }}}}
}
cout<<"TOTAL "<<total<<" centered septics with all lifts\n";
if(hist[2]!=4||C0[2]!=set<int>{6}||C2[2]!=set<int>{0}||C4[2]!=set<int>{0}||L[2]!=set<int>{0}||c2_if4[3]!=set<int>{0}||even0[3]!=set<int>{6}||even0[4]!=set<int>{6}||even0[20].count(0)||even0[22].count(0))return 1;
auto print=[](const set<int>&s){for(int x:s)cout<<x<<",";};
for(auto[z,n]:hist){cout<<"z="<<z<<" count="<<n<<" c0=";print(C0[z]);cout<<" c2=";print(C2[z]);cout<<" c4=";print(C4[z]);cout<<" lifts=";print(L[z]);cout<<" c0 if c2=c4=0=";print(even0[z]);cout<<" c2 if c4=0=";print(c2_if4[z]);cout<<" odd c0 counts=";for(auto[a,b]:odd_counts)if(a.first==z)cout<<a.second<<":"<<b<<",";cout<<"\n";}
}
