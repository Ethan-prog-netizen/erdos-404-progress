#include <iostream>
#include <vector>
#include <array>
#include <fstream>
#include <algorithm>
#include <cstdlib>
using namespace std;
struct Tag {int a,b;};
int main(){
 ifstream in("probe.txt"); vector<array<int,3>> table;
 for(int z,q,v,m;in>>z>>q>>v>>m;){if(z!=int(table.size()))abort();table.push_back({q,v,m});}
 if(table.size()!=19683)abort();
#pragma omp parallel for schedule(dynamic,7)
 for(int z=0;z<19683;z++){
 long long A=1,B=0;
 const int p=19683;
 Tag t[18];
 for(int j=0;j<18;j++){
 t[j]={(int)A,(int)B};
 long long a=27*z+10+j;
 B=(A+a*B)%p;A=A*a%(p*27);
 }
 int u=p,v=p,d=0;
 if(A%(3*p)==0){u*=3;v=729;}
 else {while((A/p*d-B)%v)d+=729;}
 vector<Tag> tags(1<<18,{0,0});
 for(int j=0;j<18;j++){
 auto [x,y]=t[17-j];
 for(int h=0;h<(1<<j);h++){
 int a=tags[h].a+x, b=tags[h].b+y;
 tags[h+(1<<j)]={a%u,((b-a/u*d)%v+v)%v};
 }}
 static thread_local vector<unsigned long long> bits(((long)p*p+63)/64);
 vector<int> cc(p);
 int q=0;
 for(auto [a,b]:tags){
 int h=b*u+a;auto &r=bits[h/64];auto mask=1ULL<<(h%64);
 if(!(r&mask)){r|=mask;cc[a%p]++;q++;}
 }
 for(auto [a,b]:tags)bits[(b*u+a)/64]=0;
 int e=0;for(int k:cc)e+=k*k;
 if(array<int,3>{q,e,*max_element(cc.begin(),cc.end())}!=table[z])abort();
 }
 cout<<"All 19683 six-row environments matched in reverse-order tag replay.\n";
}
