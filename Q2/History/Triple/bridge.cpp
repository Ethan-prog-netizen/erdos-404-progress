#include<bits/stdc++.h>
using namespace std;
using ll=long long;
struct V{int a,b,w;};
int main(){
#pragma omp parallel for schedule(dynamic)
for(int z=2;z<19683;z+=3){
 if(z%9==8)continue;
 const int K=4782969,N=531441,M=K*9;
 int x=z*27+18;
 ll f=1,g=0;
 vector<V> v[3];
 for(int j=0;j<3;j++){
 auto &r=v[j];r.push_back({0,0,1});
 for(int i=0;i<9;i++){
 int n=r.size();
 for(int h=0;h<n;h++){
 auto [a,b,w]=r[h];r[h].w*=2;
 for(int s:{-1,1})r.push_back({int((a+s*f+M)%M),int((b+s*g+N)%N),w});
 }
 int y=x+9*j+i+1;
 g=(f+g*y)%N;f=f*y%M;
 }}
 assert(f%K==0&&f%(3*K)&&g%59049==0);
 int C=0;while((C*(f/K)-g)%N)C+=59049;
 auto key=[&](int a,int b){return ll(a%59049)*N+b%729;};
 auto tag=[&](int a,int b){return ll(a%K)*N+(b-a/K*C%N+N)%N;};
 unordered_multimap<ll,V> mid;
 for(V p:v[1])mid.emplace(key(p.a,p.b),p);
 vector<V> candidates;
 for(auto [a,b,w]:v[0]){
 if(w==512||a%729||b%9)continue;
 auto [lo,hi]=mid.equal_range(key(M-a,N-b));
 for(;lo!=hi;lo++){
 auto [c,d,u]=lo->second;
 candidates.push_back({(2*M-a-c)%M,(2*N-b-d)%N,w*u});
 }}
 unordered_map<ll,int> tail;
 for(auto [a,b,w]:v[2])tail[tag(a,b)]+=w;
 ll ans=0;
 for(auto [a,b,w]:candidates)ans+=ll(w)*tail[tag(a,b)];
 assert(!(ans%2));
#pragma omp critical
 cout<<z<<" "<<ans/2<<endl;
}}
