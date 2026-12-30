#include <bits/stdc++.h>
using namespace std;
using ll=long long;
struct Part {
 int offset,n,base;
 map<int,vector<unsigned short>> rows;
 Part(int a,int k):offset(a),n(k),base(1){
 for(int i=a+1;i<=a+k;i++)for(int j=i;j%3==0;j/=3)base*=3;
 }
 const vector<unsigned short>& get(int x){
 int q=base;
 if(offset+n==27 && (x+27)%81==0)q*=3;
 x=x%q;
 int key=q+x;
 if(rows.count(key))return rows.at(key);
 auto& out=rows[key];out.resize(1<<n);
 vector<int> v(1<<n),c(q);int f=1;
 for(int i=0;i<n;i++){
 for(int j=0;j<(1<<i);j++)v[j+(1<<i)]=(v[j]+f)%q;
 f=int(1LL*f*(x+offset+i+1)%q);
 }
 for(int d=0;d<(1<<n);d++){
 int b=1;
 for(int i=d;i;i=(i-1)&d)b=max(b,++c[v[i]]);
 b=max(b,++c[0]);out[d]=b;
 for(int i=d;i;i=(i-1)&d)c[v[i]]=0;
 c[0]=0;
 }
 return out;
 }
};
int main(){
 Part a(0,9),b(9,9),c(18,9),l(0,12),r(12,15),u(0,15),v(15,12);
 int w[512];for(int i=0;i<512;i++)w[i]=1<<(9-__builtin_popcount(i));
 for(int x=0;x<19683;x+=27){
 auto&A=a.get(x);auto&B=b.get(x);auto&C=c.get(x);
 auto&L=l.get(x);auto&R=r.get(x);auto&U=u.get(x);auto&V=v.get(x);
 ll Z=0;
 for(int m=0;m<512;m++){
 map<array<int,3>,int> left,right;
 for(int i=0;i<512;i++){
 left[{A[i],L[i+512*(m%8)],U[i+512*(m%64)]}]+=w[i];
 right[{C[i],R[m/8+64*i],V[m/64+8*i]}]+=w[i];
 }
 for(auto [p,h]:left)for(auto [q,k]:right)
 Z+=ll(w[m])*h*k*min({p[0]*B[m]*q[0],p[1]*q[1],p[2]*q[2]});
 }
 cout<<x<<" "<<Z<<endl;
 }}
