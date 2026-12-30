#include<bits/stdc++.h>
using namespace std;
using ll=long long;
int pow3(int n){int v=1;while(n--)v*=3;return v;}
struct Task{int x,n,e,z; ll target;int peak;};
int main(){
 map<array<int,4>,int> p;int x,n,e,z,m;ll r;
 ifstream peaks("peaks"),counts("data");
 while(peaks>>x>>n>>e>>z>>m)p[{x,n,e,z}]=m;
 vector<Task> jobs;while(counts>>x>>n>>e>>z>>r)jobs.push_back({x,n,e,z,r,p.at({x,n,e,z})});
 assert(jobs.size()==1710);
 #pragma omp parallel for schedule(dynamic)
 for(int task=0;task<(int)jobs.size();task++){
 auto [base,N,E,Z,goal,peak]=jobs[task];
 int X=base+243*(Z+729),Q=pow3(E);
 bool weak=(base==225 && Z%3==2);
 int M=weak?729:Q;
 ll B=1LL*Q*Q,f=1,g=0;
 vector<ll>a,b;
 for(int i=1;i<=N;i++){
 a.push_back(f);b.push_back(g);
 g=(f+g*(X+i))%M;f=f*(X+i)%B;
 }
 ll C=0;
 if(!weak){
 assert(f%Q==0&&f/Q%3);
 ll u=f/Q,inv=u%3;
 for(int i=1;i<E;i++)inv=inv*((2-u*inv%Q+Q)%Q)%Q;
 C=g*inv%Q;
 assert((C*u-g)%Q==0);
 }
 vector<pair<int,int>> tags;
 ll y=0,t=0;
 for(int i=0;i<(1<<N);i++){
 if(i){
 int j=__builtin_ctz(i),sg=(i>>(j+1))&1?-1:1;
 y+=sg*a[j];t+=sg*b[j];}
 tags.emplace_back(y%Q,((t-(y/Q)*C)%M+M)%M);
 }
 sort(tags.begin(),tags.end());
 ll result=0;
 int mx=0;
 vector<int> hist(M),used;
 for(int i=0,j;i<(int)tags.size();i=j){
 vector<pair<int,int>> v;
 for(j=i;j<(int)tags.size()&&tags[i].first==tags[j].first;j++){
 if(v.empty()||v.back().first!=tags[j].second)v.emplace_back(tags[j].second,0);
 mx=max(mx,++v.back().second);
 }
 for(int h=0;h<(int)v.size();h++)for(int k=0;k<=h;k++)for(int l=0;l<=k;l++){
 int key=(v[h].first+v[k].first+v[l].first)%M;
 int w=v[h].second*v[k].second*v[l].second*(l==h?1:h==k||k==l?3:6);
 if(!hist[key])used.push_back(key);
 hist[key]+=w;
 }
 for(int key:used){result+=1LL*hist[key]*hist[key];hist[key]=0;}
 used.clear();
 }
 assert(mx==peak&&result==goal);
 }
 cout<<"All 1710 counts and multiplicities reproduced at shifted representatives."<<endl;
}
