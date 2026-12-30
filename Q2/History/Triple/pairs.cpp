#include<bits/stdc++.h>
using namespace std;
using ll=long long;
struct V{int a,b,w;};
constexpr int N=59049;
ll solve(int x,int off){
 int t=(x/27)%3==2?3:1;
 int M=1594323*t;
 ll f=1,g=0;
 vector<V> v[3];
 for(int j=0;j<3;j++){
 auto &r=v[j];r.push_back({0,0,1});
 for(int i=0;i<9;i++){
 int n=r.size();
 for(int h=0;h<n;h++){
 auto [a,b,w]=r[h];
 r[h].w*=2;
 for(int s:{-1,1})r.push_back({int((a+s*f+M)%M),int((b+s*g+N)%N),w});
 }
 int y=x+9*j+i+1;
 g=(f+g*y)%N;f=f*y%M;
 }
 }
 assert(!f&&!g);
 int m=off==2?243*t:81;
 int n=off==0?6561:19683*t;
 int h=off==0?729:243; // P18' for off=1 or 2 has valuation >=6
 auto key=[&](int a,int b){return ll(a%n)*N+b%h;};
 unordered_multimap<ll,V> mid;
 for(V p:v[1])mid.emplace(key(p.a,p.b),p);
 vector<V> candidates;
 for(auto [a,b,w]:v[0]){
 if(w==512||a%m||b%9)continue;
 auto [lo,hi]=mid.equal_range(key(M-a,N-b));
 for(;lo!=hi;lo++){
 auto [c,d,u]=lo->second;
 candidates.push_back({(2*M-a-c)%M,(2*N-b-d)%N,w*u});
 }}
 if(candidates.empty())return 0;
 unordered_map<ll,int> tail;
 for(auto [a,b,w]:v[2])tail[ll(a)*N+b]+=w;
 ll ans=0;
 for(auto [a,b,w]:candidates)ans+=ll(w)*tail[ll(a)*N+b];
 assert(!(ans%2));return ans/2;
}
int main(){
#pragma omp parallel for schedule(dynamic)
for(int z=0;z<2187;z++)for(int i=0;i<3;i++){
 ll k=solve(z*27+i*9,i);
#pragma omp critical
 cout<<z<<" "<<i<<" "<<k<<endl;
}}
