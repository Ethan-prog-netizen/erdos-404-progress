#include<bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
#pragma omp parallel for schedule(dynamic)
for(int z=0;z<atoi(argv[1]);z++){
 int x=27*z+9;
 long long f=1,g=0;
 int a[18],b[18];const int m=19683;
 for(int i=0;i<18;i++){
 a[i]=f; b[i]=g;
 g=(g*(x+i+1)+f)%m;
 f=f*(x+i+1)%(27*m);
 }
 if(f%m||g%729)abort();
 bool ex=f%(3*m)==0;
 int u=ex?3*m:m,n=ex?729:m,d=0;
 if(!ex){int h=1;while((f/m*h)%27!=1)h++;d=g*h%m;}
 static thread_local vector<unsigned long long> bits(((long)m*m+63)/64);
 vector<int>c(m),ids;
 int X=0,Y=0,q=0;
 for(int i=0;i<(1<<18);i++){
 if(i){int j=__builtin_ctz(i),s=((i>>(j+1))&1)?-1:1;X+=s*a[j];Y+=s*b[j];}
 int id=X%u*n+((Y-X/u*d)%n+n)%n;
 auto &r=bits[id/64];auto bit=1ULL<<(id%64);
 if(!(r&bit)){r|=bit;q++;c[X%m]++;ids.push_back(id/64);}
 }
 for(int a:ids)bits[a]=0;
 long long v=0;for(int a:c)v+=1LL*a*a;
#pragma omp critical
 cout<<z<<" "<<q<<" "<<v<<" "<<*max_element(c.begin(),c.end())<<endl;
}}
