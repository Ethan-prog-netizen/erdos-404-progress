#include <bits/stdc++.h>
using namespace std;
using ll=long long;
constexpr int M=1594323,N=59049,m=6561;
int main(int argc,char**argv){
#pragma omp parallel for schedule(dynamic)
for(int z=0;z<atoi(argv[1]);z++){
 int X=27*z;
 ll f=1,g=0;
 int a[27],b[27];
 for(int i=0;i<27;i++){
 a[i]=f;b[i]=g;
 g=(f+g*(X+i+1))%N;f=(f*(X+i+1))%M;
 }
 if(f||g||a[18]%m||a[18]%(3*m)==0||b[18]%729)abort();
 // quotient by multiplier of first 18 factors
 int inv=1;while((a[18]/m*inv)%243!=1)inv++;
 int d=b[18]*inv%m;
 // suffix image represented by x difference / 6561 and adjusted derivative difference / 6561
 auto idx=[&](int x,int y) {
   int r=(x/m%243+243)%243;
   int t=((y-r*d)%N+N)%N;
   if(t%m)abort();
   return r*9+t/m;
 };
 vector<int> last; int raw[243]={};
 for(int i=0;i<512;i++){
  int x=0,y=0;
  for(int j=0;j<9;j++)if(i>>j&1){x+=a[18+j];y+=b[18+j];}
  last.push_back(idx(x,y));
 }
 sort(last.begin(),last.end());last.erase(unique(last.begin(),last.end()),last.end());
 for(int j:last)raw[j/9]++;
 // d must be b*inv modulo N for a homomorphism on residual pairs
 int mx=*max_element(raw,raw+243);
 using Bits=bitset<2187>;
 vector<Bits> sh(2187);
 for(int i=0;i<2187;i++)for(int j:last){
   int r=i/9+j/9;
   int t=i%9+j%9+r/243*(243*d/m);
   sh[i].set((r%243)*9+t%9);
 }
 vector<array<int,3>> data;data.reserve(1<<18);
 int x=0,y=0;
 for(int i=0;i<(1<<18);i++){
  if(i){int j=__builtin_ctz(i),sg=(i>>(j+1))&1?-1:1;x+=sg*a[j];y+=sg*b[j];}
  int tag=(x%m)*m+((y-(x/m%9)*d)%m+m)%m;
  data.push_back({tag,x,y});
 }
 sort(data.begin(),data.end());
 int Q=0,l=0;int cnt[m]={};
 while(l<data.size()){
  int j=l+1;
  while(j<data.size()&&data[j][0]==data[l][0])j++;
  Bits r=sh[0];
  for(int h=l+1;h<j;h++)r|=sh[idx(data[h][1]-data[l][1],data[h][2]-data[l][2])];
  Q+=r.count();
  cnt[data[l][1]%m]+=j-l;l=j;
 }
 int peak=*max_element(cnt,cnt+m);
#pragma omp critical
 cout<<z<<" "<<Q<<" "<<last.size()<<" "<<peak<<" "<<mx<<endl;
}}
