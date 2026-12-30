#include<bits/stdc++.h>
using namespace std;
using ll=long long;
constexpr int m=6561,M=1594323;
template<int R,int T> void solve(int z){
 constexpr int N=m*T,W=R*T;
 int X=27*z,a[27],b[27]; ll f=1,g=0;
 for(int i=0;i<27;i++){
 a[i]=f;b[i]=g;
 g=(f+g*(X+i+1))%N; f=f*(X+i+1)%(3*M);
 }
 assert(f%M==0&&g%59049==0&&a[18]%m==0&&b[18]%729==0);
 assert((f==0)==(R==729));
 int C=(f/M)*g%N;
 int inv=1;while(a[18]/m*inv%9!=1)inv++;
 int D=b[18]*inv%m;
 auto idx=[&](int x,int y){
 assert(x%m==0);
 int w=x/m,r=(w%R+R)%R;
 int t=((y-r*D-(w-r)/R*C)%N+N)%N;
 assert(t%m==0);
 return r*T+t/m;
 };
 vector<int> last;int raw[243]={};
 for(int i=0;i<512;i++){
 int x=0,y=0;
 for(int j=0;j<9;j++)if(i>>j&1){x+=a[18+j];y+=b[18+j];}
 last.push_back(idx(x,y));
 }
 sort(last.begin(),last.end());last.erase(unique(last.begin(),last.end()),last.end());
 for(int j:last)raw[j/T%243]++;
 using Bits=bitset<W>;
 vector<Bits> sh(W);vector<bool> known(W);
 auto shift=[&](int i)->const Bits&{
 if(!known[i]){
 known[i]=true;
 for(int j:last){
 int r=i/T+j/T,t=i%T+j%T+r/R*((D*R-C)/m+T);
 sh[i].set(r%R*T+t%T);
 }}
 return sh[i];
 };
 vector<array<int,3>> data;data.reserve(1<<18);
 int x=0,y=0,cnt[m]={};
 for(int i=0;i<(1<<18);i++){
 if(i){int j=__builtin_ctz(i),sg=(i>>(j+1))&1?-1:1;x+=sg*a[j];y+=sg*b[j];}
 int tag=x%m*m+((y-x/m%9*D)%m+m)%m;
 data.push_back({tag,x,y});cnt[x%m]++;
 }
 sort(data.begin(),data.end());
 int Q=0,l=0;
 while(l<data.size()){
 int j=l+1;
 while(j<data.size()&&data[j][0]==data[l][0])j++;
 if(j==l+1)Q+=last.size();
 else{
 Bits r=shift(0);
 for(int h=l+1;h<j;h++)r|=shift(idx(data[h][1]-data[l][1],data[h][2]-data[l][2]));
 Q+=r.count();}
 l=j;
 }
#pragma omp critical
 cout<<z<<" "<<Q<<" "<<last.size()<<" "<<*max_element(cnt,cnt+m)<<" "<<*max_element(raw,raw+243)<<endl;
}
int main(){
#pragma omp parallel for schedule(dynamic)
for(int z=0;z<6561;z++)if(z%3==2)solve<729,9>(z);else solve<243,27>(z);
}
