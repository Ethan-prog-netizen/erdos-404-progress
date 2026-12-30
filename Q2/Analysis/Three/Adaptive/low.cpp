#include<bits/stdc++.h>
using namespace std;
int main(){
 const int q=6561,L=1<<18;
 for(int k=0;k<162;k++){
 int x=(k<81?27:0)+81*(k%81);
 vector<int> v(L),a(q);
 int f=1;
 for(int i=0;i<18;i++){
 for(int j=0;j<(1<<i);j++)v[j+(1<<i)]=(v[j]+f)%q;
 f=f*(x+i+1)%q;
 }
 for(int i:v)a[i]++;
 cout<<k;
 for(int i:a)cout<<" "<<i;
 cout<<endl;
 }}
