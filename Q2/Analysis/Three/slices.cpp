#include <bits/stdc++.h>
using namespace std;
using L=long long;
int pw(int e){int r=1;while(e--)r*=3;return r;}
L count6(int X,int n,int e,bool weak){
 int q=pw(e); L Q=L(q)*q;
 vector<L>s(1<<n);vector<int>t(1<<n);L F=1,G=0;
 for(int i=0;i<n;i++){
 for(int j=0;j<(1<<i);j++){
 s[j+(1<<i)]=(s[j]+F)%Q;t[j+(1<<i)]=(t[j]+G)%q;
 }
 int x=X+i+1;
 G=(F+G*x)%q; F=F*x%Q;
 }
 assert(F%q==0);
 L adj=0;
 if(!weak){assert(F/q%3!=0);while((adj*(F/q)-G)%q)++adj;}
 vector<int> first(q,-1),next(s.size()),bins;
 for(int i=0;i<(int)s.size();i++){
 int a=s[i]%q;t[i]=(t[i]+q-(s[i]/q)*adj%q)%q;
 next[i]=first[a];if(next[i]<0)bins.push_back(a);first[a]=i;
 }
 vector<int> h(q),V,used;
 L W=0;
 for(int a:bins){
 V.clear();for(int j=first[a];j>=0;j=next[j])V.push_back(t[j]);
 int m=V.size();assert(m<=300);
 if(weak)for(auto& w:V)w%=729;
 if(m==1){W++;continue;}
 for(int i=0;i<m;i++)for(int j=i;j<m;j++){
 int mod=weak?729:q;int v=V[i]+V[j];if(v>=mod)v-=mod;
 for(int k=j;k<m;k++){
 int w=v+V[k];if(w>=mod)w-=mod;
 if(!h[w])used.push_back(w);
 h[w]+=i==k?1:(i==j||j==k?3:6);
 }}
 for(int w:used){W+=L(h[w])*h[w];h[w]=0;}
 used.clear();
 }
 return W;
}
int main(){
 vector<array<int,4>> jobs;
 for(int x=27;x<=243;x+=27){
 int e=x==216?11:x%81==54?10:9;
 jobs.push_back({x,9,4,0});
 for(int z=0;z<pw(e-5);z++)jobs.push_back({x+9,18,e,z});
 }
 #pragma omp parallel for schedule(dynamic)
 for(int i=0;i<(int)jobs.size();i++){
 auto [x,n,e,z]=jobs[i]; L r=count6(x+243*z,n,e,x==225&&z%3==2);
 #pragma omp critical
 cout<<x<<" "<<n<<" "<<e<<" "<<z<<" "<<r<<endl;
 }
}
