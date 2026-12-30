#include <bits/stdc++.h>
using namespace std;
int main(){
 ifstream in("table");vector<array<int,4>> rows;
 int z,Q,w,b,c;
 while(in>>z>>Q>>w>>b>>c){if(z!=rows.size())abort();rows.push_back({Q,w,b,c});}
 if(rows.size()!=2187)abort();
#pragma omp parallel for schedule(dynamic)
 for(int i=0;i<2187;i++){
 const int M=1594323,N=59049,T=6561;
 // use another lift of the input
 long long a=1,h=0,x=27LL*i+N;
 using P=pair<int,int>;
 vector<P> ab;
 for(int j=1;j<=27;j++){
 ab.emplace_back(a,h);
 h=(h*(x+j)+a)%N;a=(a*(x+j))%M;
 }
 if(a||h)abort();
 int D=0;while((D*(ab[18].first/T)-ab[18].second)%T)D+=729;
 auto sums=[&](int l,int r){
 vector<P> L(1<<(r-l));
 int n=1;for(int j=r-1;j>=l;j--){
 for(int t=0;t<n;t++)L[t+n]={(L[t].first+ab[j].first)%M,(L[t].second+ab[j].second)%N};
 n*=2;}
 return L;};
 auto encode=[&](P p){
 int X=p.first/T,Y=(p.second-D*X%N+N)%N;
 return P{p.first%T*T+Y%T,(Y/T)*243+X};};
 vector<bitset<2187>> shifts(2187);
 set<int> vals;
 int freq[243]={};
 for(P p:sums(18,27)){auto [id,v]=encode(p);if(id)abort();vals.insert(v);}
 for(int v:vals){
 freq[v%243]++;
 for(int j=0;j<2187;j++)shifts[j][(v/243+j/243)%9*243+(j%243+v%243)%243]=true;}
 vector<P> vec; int cnt[T]={};
 for(P p:sums(0,18)){cnt[p.first%T]++;vec.push_back(encode(p));}
 sort(vec.begin(),vec.end());
 int total=0;bitset<2187> row;int prev=-1;
 for(auto [id,v]:vec){
 if(id!=prev){total+=row.count();prev=id;row.reset();}
 row|=shifts[v];}
 total+=row.count();
 if(rows[i]!=array<int,4>{total,(int)vals.size(),*max_element(cnt,cnt+T),*max_element(freq,freq+243)})abort();
 }
 cout<<"All 2187 full-group counts and multiplicity checks matched at a different lift.\n";
}
