#include <iostream>
#include <array>
#include <vector>
#include <unordered_map>
#include <cstdint>
#include <algorithm>
using namespace std;
struct Big {
 array<uint64_t,4> d{};
 Big(uint64_t a=0){d[0]=a;}
 void add(Big b){ __uint128_t c=0;for(int i=0;i<4;i++){c+=__uint128_t(d[i])+b.d[i];d[i]=(uint64_t)c;c>>=64;}if(c)abort();}
 Big times(uint64_t q)const{Big a;__uint128_t c=0;for(int i=0;i<4;i++){c+=__uint128_t(d[i])*q;a.d[i]=(uint64_t)c;c>>=64;}if(c)abort();return a;}
 long double num()const{long double x=0;for(int i=3;i>=0;i--)x=x*18446744073709551616.0L+d[i];return x;}
 string show()const{auto a=d;string s;while(a[0]||a[1]||a[2]||a[3]){__uint128_t r=0;for(int i=3;i>=0;i--){r=(r<<64)+a[i];a[i]=(uint64_t)(r/10);r%=10;}s.push_back(char('0'+r));}reverse(s.begin(),s.end());return s.empty()?"0":s;}
 bool less(const Big&o)const{for(int i=3;i>=0;i--)if(d[i]!=o.d[i])return d[i]<o.d[i];return false;}
};
struct Row{int s,r,Q;};
int main(){
 int H,M,C,Ncap;uint64_t Q0,delta;
 cin>>H>>M>>C>>Ncap>>Q0>>delta;
 Big thresh(delta),total,Q(Q0);
 string v(3*M,0);v[0]=2;for(int i=1;i<M;i++)v[3*i]=1;
 unordered_map<string,Big> cur,nx;cur[v]=1;
 for(int j=1;j<=H;j++){
   total=total.times(3);thresh=thresh.times(3);Q=Q.times(3);
   int f;cin>>f;vector<Row> rows(M);for(auto&r:rows)cin>>r.s>>r.r>>r.Q;
   vector<vector<uint64_t>> B(M,vector<uint64_t>(Ncap+1));for(auto& row:B)for(auto& a:row)cin>>a;
   nx.clear();
   for(const auto& it:cur)for(int z=0;z<3;z++){
      auto &u=it.first; array<int,24> p{},N{}; int alive=0,lo=100000;uint64_t bound=Q0;
      for(int i=0;i<M;i++){
        int n0=(unsigned char)u[i*3];if(!n0)continue;
        auto rw=rows[i];int old=(unsigned char)u[3*i+1]+256*(unsigned char)u[3*i+2];int a=old*f;
        int d=((z+3-a%3)*rw.s)%3,w=rw.r*(n0-1)+rw.Q;if(d>=w)continue;
        N[i]=1+(w-1-d)/3;p[i]=a+d*rw.s;lo=min(lo,p[i]);alive++;
        if(i)bound=min(bound,B[i][min(Ncap,N[i])]);
      }
      if(!N[0]||(N[1]==N[0]&&p[1]==p[0]))continue;
      if(alive==1||j==H||bound<Q0/10000){total.add(it.second.times(bound));continue;}
      string s(M*3,0);
      for(int i=0;i<M;i++)if(N[i]){
        int q=p[i]-lo;if(q%3||N[i]>250)abort();q/=3;if(q>65535)abort();
        s[3*i]=N[i];s[3*i+1]=q%256;s[3*i+2]=q/256;
      }
      nx[s].add(it.second);
   }
   if((int)nx.size()>C){
      struct Pick{const string *s;const Big*n;uint64_t d;long double v;};
      vector<Pick> w;w.reserve(nx.size());
      for(const auto&[s,n]:nx){
        uint64_t d=Q0;
        for(int i=1;i<M;i++){const int k=(unsigned char)s[3*i];if(k)d=min(d,B[i][min(Ncap,k)]);}
        w.push_back({&s,&n,d,n.num()*d});
      }
      nth_element(w.begin(),w.begin()+C,w.end(),[](auto&a,auto&b){return a.v>b.v||(a.v==b.v&&*a.s<*b.s);});
      cur.clear();
      for(int i=0;i<C;i++)cur.emplace(*w[i].s,*w[i].n);
      for(size_t i=C;i<w.size();i++)total.add(w[i].n->times(w[i].d));
   }else cur.swap(nx);
   if(j%10==0)cerr<<j<<" "<<cur.size()<<" upper so far "<<(double)(total.num()/Q.num())<<endl;
 }
 cout<<"upper "<<total.show()<<"/"<<Q.show()
     <<"; left minus right lower "<<thresh.show()<<"/"<<Q.show()<<endl;
 if(!total.times(1000).less(Q.times(69)) ||
    !Q.times(81).less(thresh.times(1000))) return 1;
 cout<<"certified upper<69/1000 and lower>81/1000"<<endl;
}

