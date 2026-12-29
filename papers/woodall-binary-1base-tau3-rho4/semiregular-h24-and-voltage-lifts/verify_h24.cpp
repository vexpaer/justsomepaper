#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <cassert>
using namespace std;
int main(){
const uint32_t sink[]={525320,1049096,2097472,132160,262404,131588,2113568,1081376,540674,262274,98320,65680,8394752,4204544,12289,2114,2114,4132,4132,8216,8216,49280,49280,196864,196864,786944,786944,3146752,3146752,12582913,12582913,12582913};
const uint32_t C=4208640;array<int,128> mx;mx.fill(-100);
for(uint32_t m=1;m<(1u<<24)-1;m++){
 int n=0;
 for(uint32_t row:sink)n+=((m&row)==row);
 int g=n-__builtin_popcount(m)-__builtin_popcount(m&C);
 mx[m&127]=max(mx[m&127],g);
}
int good=0,bad=0;
const uint32_t nonbases[]={51,85,15,105}; // 0145,0246,0123,0356
for(uint32_t B=0;B<128;B++)if(__builtin_popcount(B)==4){
 bool ok=true;
 for(uint32_t a=0;a<128;a++)if(__builtin_popcount(a&B)<mx[a]+1){ok=false;break;}
 bool expected=true;for(uint32_t n:nonbases)if(B==n)expected=false;
 assert(ok==expected);
 if(ok)good++;else bad++;
}
assert(good==31&&bad==4);
cout<<"16777214 actual proper source sets: 31 bases, 4 exact nonbases PASS\n";
}
