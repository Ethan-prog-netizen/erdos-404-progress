#include <cstdio>
#include <vector>
#include <algorithm>
using namespace std;
int main(){
for(auto [start,n]: vector<pair<int,int>>{{0,12},{12,15},{0,15},{15,12},{0,9},{9,9},{18,9}}) {
if(n>15)continue;
int q=1;for(int i=start+1;i<=n+start;i++)for(int j=i;j%3==0;j/=3)q*=3;
int mod=q;for(int x=start;x<mod*(start+n==27?3:1);x+=27){
q=mod;if(start+n==27 && (x+n)%81==0)q*=3;else if(x>=mod)continue;
vector<int> val(1<<n),c(q);
int p=1;
for(int i=0;i<n;i++){
for(int j=0;j<(1<<i);j++)val[j+(1<<i)]=(val[j]+p)%q;
p=p*(x+i+1)%q;
}
long long cost=0;
for(int d=0;d<(1<<n);d++){
int b=1;
for(int i=d;i;i=(i-1)&d)b=max(b,++c[val[i]]);
b=max(b,++c[0]);
cost+=(1ll<<(n-__builtin_popcount(d)))*b;
for(int i=d;i;i=(i-1)&d)c[val[i]]=0;
c[0]=0;
}
printf("%d %d %d %d %lld\n",n,start,x,q,cost);
}
}}
