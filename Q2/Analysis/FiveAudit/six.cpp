#include <iostream>
#include <cstdint>
#include <algorithm>
#include <vector>
using namespace std;
// tags modulo (3^8,0; d,3^8) or (3^9,0; 0,3^6)
int main(int argc,char**argv){
#pragma omp parallel for schedule(dynamic)
for(int z=0;z<atoi(argv[1]);z++){
 int x=27*z;
 long long f=1,g=0;
 int a[18],b[18];
 for(int i=0;i<18;i++){
 a[i]=f; b[i]=g;
 g=(g*(x+i+1)+f)%6561;
 f=f*(x+i+1)%59049;
 }
 if(f%6561||g%729)abort();
 bool ex=f%19683==0;
 int m=ex?19683:6561,n=ex?729:6561,d=0;
 if(!ex){int h=1;while((f/6561*h)%9!=1)h++;d=g*h%6561;}
 vector<uint64_t>bits((m*n+63)/64);
 vector<int>c(6561);
 int X=0,Y=0,q=0;
 for(int i=0;i<(1<<18);i++){
 if(i){int j=__builtin_ctz(i),s=((i>>(j+1))&1)?-1:1;X+=s*a[j];Y+=s*b[j];}
 int id=X%m*n+((Y-X/m*d)%n+n)%n;
 uint64_t &r=bits[id/64],bit=1ULL<<(id%64);
 if(!(r&bit)){r|=bit;q++;c[X%6561]++;}
 }
 long long v=0;for(int a:c)v+=1LL*a*a;
#pragma omp critical
 cout<<z<<" "<<q<<" "<<v<<" "<<*max_element(c.begin(),c.end())<<endl;
}}
