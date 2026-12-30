#include <bits/stdc++.h>
using namespace std;
using ll=long long;
const int q=19683, N=1<<18;
const ll mod=ll(q)*q;
int main(){
#pragma omp parallel for schedule(dynamic)
for(int k=0;k<243;k++){
 int x=9+81*k;
 vector<vector<int>> a(q);
 vector<ll> s(N),t(N);
 ll f=1,g=0;
 for(int j=0;j<18;j++){
 for(int i=0;i<(1<<j);i++){
 s[i+(1<<j)]=(s[i]+f)%mod;
 t[i+(1<<j)]=(t[i]+g)%q;
 }
 g=(f+g*(x+j+1))%q;f=f*(x+j+1)%mod;
 }
 assert(f%q==0 && f/q%3);
 ll adj=0;while((adj*(f/q)-g)%q)++adj;
 for(int i=0;i<N;i++)a[s[i]%q].push_back((t[i]+q-(s[i]/q)*adj%q)%q);
 vector<ll> c(q),b(2*q);
 int M=0;
 for(auto& v:a){
 M=max(M,int(v.size()));
 for(int i:v)for(int j:v)++c[(i-j+q)%q];
 }
 vector<int> keys;
 for(int i=0;i<q;i++)if(c[i])keys.push_back(i);
 for(int i:keys)for(int j:keys)b[i+j]+=c[i]*c[j];
 ll H=0;
 for(int i=0;i<q;i++){b[i]+=b[i+q];H+=b[i]*c[i];}
 vector<ll> cost;
 for(auto& v:a)for(int i:v){
 ll z=-b[0];
 for(int j:v)z+=2*b[(i-j+q)%q];
 cost.push_back(z);
 }
 sort(cost.rbegin(),cost.rend());
 // linear penalty for each deletion above a fixed excess budget
 ll T=cost[5000],excess=0;for(ll y:cost)excess+=max(0LL,y-T);
#pragma omp critical
 cout<<k<<" "<<H<<" "<<b[0]<<" "<<T<<" "<<excess<<" "<<M<<endl;
}}
