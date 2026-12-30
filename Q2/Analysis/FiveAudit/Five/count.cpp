#include<bits/stdc++.h>
using namespace std;
using I=long long;
int main(int argc,char**argv){
#pragma omp parallel for schedule(dynamic)
for(int z=0;z<atoi(argv[1]);z++){
 const int m=15625;
 int X=z*25;
 I a=1,b=0;I f[25],g[25];
 for(int j=0;j<25;j++){
 f[j]=a;g[j]=b;
 b=(a+b*(X+j+1))%(m*125LL);a=a*(X+j+1)%(m*125LL);
 }
 bool ex=a%(5*m)==0;
 int N=ex?625:3125,M=ex?5*m:m,d=0;
 if(!ex){I r=1;while((a/m)*r%5!=1)r++;d=b*r%N;}
 // tag group is cyclic-by-cyclic. sort by x mod 625, then index in small bitset
 int lo[25],hi[25],der[25];
 for(int i=0;i<25;i++){lo[i]=f[i]%625;hi[i]=(f[i]/625)%(5*(M/625));der[i]=g[i]%N;}
 vector<vector<pair<int,int>>> T(625);
 for(int i=0;i<8192;i++){
 int x=0,y=0;for(int j=0;j<13;j++)if(i>>j&1){x+=lo[j]+625*hi[j];y+=der[j];}
 T[x%625].emplace_back(x/625,y%N);
 }
 int xx[4096],yy[4096],rr[4096];
 for(int i=0;i<4096;i++){int x=0,y=0;for(int j=0;j<12;j++)if(i>>j&1){x+=lo[13+j]+625*hi[13+j];y+=der[13+j];}xx[i]=x/625;yy[i]=y%N;rr[i]=x%625;}
 int cnt=0;
 for(int l=0;l<625;l++){
 uint64_t bits[1221]={};
 for(int j=0;j<4096;j++){
 int u=l-rr[j],v=xx[j]+(u<0);
 for(auto [h,y]:T[u+(u<0?625:0)]){
 int x=h+v;int id;
 if(ex)id=x%125*625+(y+yy[j])%625;
 else id=x%25*3125+(y+yy[j]+15625-(x/25%5)*d)%3125;
 bits[id>>6]|=1ULL<<(id&63);
 }}
 for(auto b:bits)cnt+=__builtin_popcountll(b);
 }
#pragma omp critical
 cout<<z<<" "<<cnt<<endl;
}}
