#include <bits/stdc++.h>
using namespace std;
using ll=long long;using Z=__int128_t;
constexpr int P=1<<27,A=P-2*(384*(1<<18)-99444000),B=P-2*(384*(1<<18)-97788000),C=97788000;
Z pw(int e){Z q=1;while(e-->0)q*=3;return q;}
int mod(Z x,int q){return int((x%q+q)%q);}
ll inv(ll a,ll q){
 ll x=1,y=0,b=q;
 while(b){ll h=a/b;a-=b*h;swap(a,b);x-=y*h;swap(x,y);}
 assert(a==1);return mod(x,q);
}
struct Nine{
 Z val[512];int der[512];
 vector<int> bucket[81];
 void build(Z X,int off,Z& f,Z& g,Z big,int m){
 val[0]=der[0]=0;
 for(int j=0;j<9;j++){
 for(int h=0;h<(1<<j);h++){val[h+(1<<j)]=(val[h]+f)%big;der[h+(1<<j)]=(der[h]+g)%m;}
 Z a=(X+off+j+1)%big;
 g=(f+g*a)%m;f=((f*(a%1000000000)%big)+(f*(a/1000000000)%big)*1000000000)%big;
 }}
};
struct Group{
 Nine L[3];Z X,big,D;int phase,K,N,M,adjust,cut,fullC,cap;
 int tag(int w,bool full=false){
 int m=full?M:N, k=full?M:K, adj=full?fullC:adjust;
 int y=0;Z x=0;
 for(int j=0;j<3;j++){int i=(w>>(9*j))&511;y+=L[j].der[i];x+=L[j].val[i];}
 return mod(y-(x/k)*adj,m);
 }
 Z value(int w){return L[0].val[w&511]+L[1].val[(w>>9)&511]+L[2].val[w>>18];}
 void init(Z X0,int p,int total,int e){
 X=X0;phase=p;cut=p==8?C:(p%3==2?B:A);
 K=p%3==2?4782969:1594323;N=p%3==2?59049:177147;
 M=p==0||p==3||p==6?1594323:0;
 cap=p==8?0:cut;
 // big supplies enough digits for value, quotient adjustments and D unit.
 big=pw(max({total+1,18,e+1}));Z f=1,g=0;
 int m=max(M,N);
 for(int j=0;j<3;j++){
 L[j].build(X,j*9,f,g,big,m);
 int step=j==0?1:j==1?81:6561;
 for(int i=0;i<512;i++)L[j].bucket[(L[j].val[i]/step)%81].push_back(i);
 }
 D=f;
 assert(D%pw(e)==0&&D%pw(e+1)!=0);
 adjust=p%3==2?0:mod(g*inv((f/K)%3,3),N);
 fullC=M?mod(g*inv((f/M)%27,27),M):0;
 if(p==8){
 set<pair<int,int>> tags;
 for(int i=0;i<512;i++){
 tags.insert({int(L[2].val[i]%K),L[2].der[i]%N});
 if((int)tags.size()*(1<<18)<=C)cap=(i+1)*(1<<18);
 }
 assert(tags.size()==384);
 }}
 vector<int> qualify(Z target){
 int a=mod(target,K);
 vector<pair<int,int>> tmp;
 for(int i:L[0].bucket[a%81]){
 int y=mod(a-L[0].val[i],K);
 for(int j:L[1].bucket[(y/81)%81]){
 int z=mod(y-L[1].val[j],K);
 for(int k:L[2].bucket[(z/6561)%81]){
 if(L[2].val[k]%K!=z)continue;
 int w=i+(j<<9)+(k<<18);tmp.emplace_back(tag(w),w);
 }}}
 sort(tmp.begin(),tmp.end());
 vector<int> r;
 for(int l=0;l<(int)tmp.size();){
 int t=l+1;while(t<(int)tmp.size()&&tmp[t].first==tmp[l].first)t++;
 int b=tmp[l].second;
 if(phase==8){if(b<cap)r.push_back(b);}
 else{
 b&=262143; for(int j=l+1;j<t;j++)b=min(b,tmp[j].second&262143);
 b&=262143;
 for(int j=l;j<t;j++){int w=tmp[j].second;if((w&262143)==b&&w<cap)r.push_back(w);}
 }
 l=t;
 }
 return r;
 }
};
struct Guard{
 Nine v[2];int M,C,base;
 vector<int> low[729],high[81];
 void init(Z X,int e){
 M=pw(e);base=pw(e-4);
 Z big=M*81,f=1,g=0;
 for(int j=0;j<2;j++)v[j].build(X,j*9,f,g,big,M);
 C=mod(g*inv(f/M,81),M);
 for(int i=0;i<512;i++){
 low[v[0].val[i]%base].push_back(i);
 high[(v[1].val[i]/base)%81].push_back(i);
 }}
 bool ok(int prev,int next){
 int a=prev>>18,b=next&511;
 Z x=v[0].val[a]+v[1].val[b];int y=v[0].der[a]+v[1].der[b];
 for(int i:low[x%base]){
 if(i>=a)break;
 int t=mod(x-v[0].val[i],M);
 for(int j:high[t/base]){
 Z d=x-v[0].val[i]-v[1].val[j];
 if((y-v[0].der[i]-v[1].der[j]-C*(d/M))%M==0)return false;
 }}
 return true;
 }
};
int peak(vector<int>& r,int threshold){
 int m=r.size();if(!m)return 0;
 static thread_local int cnt[1594323];static thread_local vector<int> keys;
 int mx=0;
 for(int i=0;i<m&&mx<threshold;i++)for(int j=i;j<m&&mx<threshold;j++){
 int a=r[i]+r[j];
 for(int k=j;k<m;k++){
 int z=a+r[k];if(z>=1594323)z-=1594323;if(z>=1594323)z-=1594323;
 if(cnt[z]==0)keys.push_back(z);
 mx=max(mx,cnt[z]+=i==k?1:(i==j||k==j)?3:6);
 }}
 for(int z:keys)cnt[z]=0;
 keys.clear();return mx;
}
int run(ll z,int p,int*raw,int threshold,int trials){
 Z X=243*Z(z)+27*p;
 int n=(p==0?1:3);
 int tot=p==0?13:p==7?41:40;
 Group G[3];Guard H[2];
 int e[]={13,p==7?15:14,13};
 Z target=0;
 for(int i=n-1;i>=0;i--){
 G[i].init(X+i*27,(p+i)%9,i==0?tot:i==1?tot-13:13,e[i]);
 target=(G[i].value(raw[i])+(G[i].D%pw(i==0?tot:i==1?tot-13:13))*target)%pw(i==0?tot:i==1?tot-13:13);
 if(i&&!(i==2&&p==7))H[i-1].init(X+27*i-9,i==1?9:10);
 }
 int mx=0,done=0;
 auto recur=[&](auto&&self,int i,Z y,int prev,int rem)->void{
 vector<int> list=G[i].qualify(y);
 vector<int> labels;
 for(int w:list){
 if(i&&!(i==2&&p==7)&&!H[i-1].ok(prev,w))continue;
 Z diff=y-G[i].value(w);
 if(diff%pw(e[i]))continue;
 if(i==n-1)labels.push_back(G[i].tag(w,true));
 else{
 ll q=pw(rem-e[i]);
 Z a=mod(0,1);a=((diff/pw(e[i]))%q)*inv((G[i].D/pw(e[i]))%q,q)%q;
 self(self,i+1,a,w,rem-e[i]);
 if(mx>=threshold||done>=trials)return;
 }
 }
 if(i==n-1){mx=max(mx,peak(labels,threshold));done++;}
 };
 recur(recur,0,target,0,tot);return mx;
}
int main(int argc,char**argv){
 int n=atoi(argv[1]);int threshold=atoi(argv[2]),trials=atoi(argv[3]);
 vector<array<ll,5>> inputs(n);
 for(auto &r:inputs)for(auto &c:r)if(!(cin>>c))abort();
#pragma omp parallel for schedule(dynamic)
 for(int i=0;i<n;i++){
 auto a=inputs[i];int raw[]={int(a[2]),int(a[3]),int(a[4])};
 int mx=run(a[0],a[1],raw,threshold,trials);
#pragma omp critical
 cout<<i<<" "<<a[1]<<" "<<mx<<endl;
 }}
