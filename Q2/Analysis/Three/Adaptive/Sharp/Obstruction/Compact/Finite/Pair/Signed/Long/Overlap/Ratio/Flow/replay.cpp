#include<bits/stdc++.h>
using namespace std;
using P=pair<int,int>;
int main(){
 ifstream in("table");vector<array<int,4>> rows;
 int z,Q,w,b,c;
 while(in>>z>>Q>>w>>b>>c){assert(z==rows.size());rows.push_back({Q,w,b,c});}
 assert(rows.size()==6561);
#pragma omp parallel for schedule(dynamic)
 for(int i=0;i<6561;i++){
 const int M=4782969,T=6561;
 int R=i%3==2?729:243,N=T*(6561/R);
 long long a=1,h=0,x=27LL*i+177147;
 vector<P> ab;
 for(int j=1;j<=27;j++){
 ab.emplace_back(a,h);
 h=(h*(x+j)+a)%N;a=(a*(x+j))%M;
 }
 int C=0;
 if(a)while((C*(a/1594323)-h)%N)C+=59049;
 else assert(h==0);
 int D=0;while((D*(ab[18].first/T)-ab[18].second)%T)D+=729;
 auto sums=[&](int l,int r){
 vector<P> L(1<<(r-l));
 int n=1;for(int j=r-1;j>=l;j--){
 for(int t=0;t<n;t++)L[t+n]={(L[t].first+ab[j].first)%M,(L[t].second+ab[j].second)%N};
 n*=2;}
 return L;};
 auto encode=[&](P p){
 int X=p.first/T,Y=((p.second-D*X-C*(X/R))%N+N)%N;
 // D*R is a multiple of N
 assert(D*R%N==0);
 return P{p.first%T*T+Y%T,(Y/T)*R+X%R};};
 set<int> vals;
 int freq[243]={};
 for(P p:sums(18,27)){auto [id,v]=encode(p);assert(!id);vals.insert(v);}
 for(int v:vals)freq[v%R%243]++;
 vector<P> vec; int cnt[T]={};
 for(P p:sums(0,18)){cnt[p.first%T]++;vec.push_back(encode(p));}
 sort(vec.begin(),vec.end());
 int total=0;bitset<6561> row;int prev=-1;
 vector<bitset<6561>> shifts(6561);
 for(auto [id,v]:vec){
 if(id!=prev){total+=row.count();prev=id;row.reset();}
 if(!shifts[v][v])for(int j:vals){
 int u=v%R+j%R,t=v/R+j/R-u/R*(C/T)+N/T;
 shifts[v][t%(N/T)*R+u%R]=true;}
 row|=shifts[v];}
 total+=row.count();
 assert((rows[i]==array<int,4>{total,(int)vals.size(),*max_element(cnt,cnt+T),*max_element(freq,freq+243)}));
 }
 cout<<"All 6561 refined counts and peak checks matched at a different lift.\n";
}
