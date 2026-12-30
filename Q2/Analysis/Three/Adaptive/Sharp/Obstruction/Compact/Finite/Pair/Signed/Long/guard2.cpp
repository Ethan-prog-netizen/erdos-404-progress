#include<bits/stdc++.h>
using namespace std;
using ll=long long;
int main(){
#pragma omp parallel for schedule(dynamic)
for(int z=0;z<2187;z++){
 
 int N=19683;
 if(z%3!=2||z%9==8)continue;N=59049;
 int X=27*z+18;
 ll f=1,g=0;
 vector<pair<int,int>> v={{0,0}};
 for(int i=0;i<18;i++){
 for(int j=0;j<(1<<i);j++)v.emplace_back((v[j].first+f)%(N*81),(v[j].second+g)%N);
 g=(f+g*(X+i+1))%N; f=f*(X+i+1)%(N*81);
 }
 assert(f%N==0&&f%(N*3)!=0&&g%(N/81)==0);
 int C=0;while((C*(f/N)-g)%N)C+=N/81;
 vector<pair<ll,int>> t;
 for(int j=0;j<v.size();j++){
 auto [a,b]=v[j];t.emplace_back(ll(a%N)*N+(b-a/N*C%N+N)%N,j);
 }
 sort(t.begin(),t.end());
 int count[512]={},tot=0;
 for(int i=0;i<t.size();){
 int j=i+1;while(j<t.size()&&t[j].first==t[i].first)j++;
 int best=512;for(int h=i;h<j;h++)best=min(best,t[h].second%512);
 for(int h=i;h<j;h++)if(t[h].second%512!=best)count[t[h].second/512]++,tot++;
 i=j;
 }
#pragma omp critical
 cout<<z<<" "<<tot<<" "<<*max_element(count,count+512)<<endl;
}}
