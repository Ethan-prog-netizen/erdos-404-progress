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
 if(offset+n>=27 && (x+27)%81==0)q*=3;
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
using W=__int128_t;
string digits(W a){return a<10?string(1,char(48+a)):digits(a/10)+char(48+a%10);}
struct Grid {
 vector<ll> v;
 vector<int> keys; map<array<int,3>,ll> more;
 Grid(): v(64*65*65){}
 void add(int i,int a,int b,ll t){
 if(a>64||b>64){more[{i,a,b}]+=t;return;}
 int k=i*65*65+a*65+b;
 if(!v[k])keys.push_back(k);
 v[k]+=t;
 }
};
struct Hist{
 map<pair<int,int>,ll> d[64];
 W total=0;
 void load(Grid& A){
 for(auto [s,h]:A.more)d[s[0]][{s[1],s[2]}]=h;
 for(int k:A.keys)d[k/(65*65)][{k/65%65,k%65}]=A.v[k];
 }
};
int main(){
 int w[512];for(int i=0;i<512;i++)w[i]=1<<(9-__builtin_popcount(i));
 vector<Hist> X(729),Y(729);
 #pragma omp parallel
 {
 Part a(0,9),b(9,9),c(18,9),l(0,12),r(12,15),u(0,15),v(15,12);
 Part d(9,12),e(12,9),f(6,9),g(6,12);
 #pragma omp for schedule(static)
 for(int z=0;z<729;z++){
 Grid xx,yy;
 int x=27*z;
 auto&A=a.get(x);auto&B=b.get(x);auto&C=c.get(x);
 auto&L=l.get(x);auto&R=r.get(x);auto&U=u.get(x);auto&V=v.get(x);
 auto&D=d.get(x);auto&E=e.get(x);auto&F=f.get(x);auto&G=g.get(x);
 for(int m=0;m<512;m++){
 map<array<int,3>,int> left,right;
 array<int,3> p[512],q[512];
 for(int i=0;i<512;i++){
 left[p[i]={A[i],L[i+512*(m%8)],U[i+512*(m%64)]}]+=w[i];
 right[q[i]={C[i],R[m/8+64*i],V[m/64+8*i]}]+=w[i];
 }
 for(int j=0;j<512;j++){
 int h=D[m+512*(j%8)],k=E[m/8+64*(j%8)];
 for(auto [s,t]:left){
 int z0=min({s[0]*B[m]*q[j][0],s[1]*q[j][1],s[2]*q[j][2]});
 int z1=min(s[0]*h,s[1]*k);
 ll weight=ll(w[m])*w[j]*t;
 xx.add(j/8,z0,z1,weight);
 X[z].total+=W(weight)*z0;
 }
 h=F[j/64+8*(m%64)];k=G[j/64+8*m];
 for(auto [s,t]:right){
 int z0=min({p[j][0]*B[m]*s[0],p[j][1]*s[1],p[j][2]*s[2]});
 int z1=min(h*s[2],k*s[0]);
 ll weight=ll(w[m])*w[j]*t;
 yy.add(j%64,z0,z1,weight);
 Y[z].total+=W(weight)*z0;
 }
 }
 }
 X[z].load(xx);Y[z].load(yy);assert(X[z].total==Y[z].total);
 if(z%30==0)cerr<<z<<endl;
 }
 }
 Part bridge(21,12);
 for(int z=0;z<729;z++){
 auto& H=bridge.get(27*z);
 auto& P=X[z];auto& Q=Y[(z+1)%729];
 W cost=0;
 W shortCost[64]={};
 for(int j=0;j<64;j++)for(auto [s,t]:Q.d[j])shortCost[j]+=W(s.second)*t;
 for(int i=0;i<64;i++){
 W next=0;
 for(int j=0;j<64;j++)next+=H[i+64*j]*shortCost[j];
 for(auto [p,h]:P.d[i])cost+=W(h)*min(W(Q.total)*p.first,W(next)*p.second);
 }
 cout<<z<<" "<<digits(P.total)<<" "<<digits(cost)<<endl;
 }
}
