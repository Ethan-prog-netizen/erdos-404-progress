#include<bits/stdc++.h>
using namespace std;
long long score(int x,int n,int m){
 int a[20],b=1;
 for(int i=0;i<n;i++){a[i]=b;b=b*(x+i+1)%m;}
 long long total=0;
 vector<int>c(m);c[0]=1;
 auto rec=[&](auto&& self,int i,long long w,vector<int> &v)->void{
 if(i==n){total+=w * *max_element(v.begin(),v.end());return;}
 self(self,i+1,w*2,v);
 vector<int>u=v;for(int j=0;j<m;j++)u[(j+a[i])%m]+=v[j];self(self,i+1,w,u);
 };
 rec(rec,0,1,c);return total;}
int main(){cout<<score(0,10,25)<<endl;for(int i=0;i<25;i++)cout<<score(i*25+10,15,625)<<endl;}
