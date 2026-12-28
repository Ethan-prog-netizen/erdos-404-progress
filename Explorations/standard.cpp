#include <gmpxx.h>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
using Z=mpz_class;
using I=long;
constexpr I p=19,H=2476099,Q=p*H,T=p*Q;
static_assert(sizeof(I)>=8);
Z rot(const Z& z,I k,I n){
 Z a,b;
 mpz_mul_2exp(a.get_mpz_t(),z.get_mpz_t(),k);
 mpz_fdiv_r_2exp(a.get_mpz_t(),a.get_mpz_t(),n);
 mpz_fdiv_q_2exp(b.get_mpz_t(),z.get_mpz_t(),n-k);
 return a|b;
}
void run(I m,int side,int extra){
 I s=m*130321-76;
 I x=1;
 std::vector<I> sums{0};
 for(int i=0;i<19;i++){
  if((i>=9)==side){
   int n=sums.size();
   for(int j=0;j<n;j++)sums.push_back((sums[j]+x)%Q);
  }
  x=x*(s+i+1)%Q;
 }
 Z c=x/p, inv;
 if(x%p || !mpz_invert(inv.get_mpz_t(),c.get_mpz_t(),Z(H).get_mpz_t()))abort();
 Z z=1;
 x=1;
 for(int i=0;i<57;i++){
  if((i%19>=9 && i!=extra)==side)z|=rot(z,x,Q);
  x=x*(s+19+i+1)%Q;
 }
 Z orig=z; Z full=(Z(1)<<H)-1, good=full;
 for(int i=0;i<19;i++){good&=z;z>>=H;}
 I holes=H-mpz_popcount(good.get_mpz_t()),mx=0,miss=0;
 I fail=0;
 std::vector<I> offset[19][19];
 for(I j=0;j<p;j++){
  I start=s+j*Q;
  I y=1;
  std::vector<I> pre{0};
  for(int i=0;i<19;i++){
   if((i>=9)==side){
    int n=pre.size();
    for(int k=0;k<n;k++) pre.push_back((pre[k]+y)%T);
   }
   y=y*(start+i+1)%T;
  }
  Z d=y/p,v;
  if(y%p || !mpz_invert(v.get_mpz_t(),d.get_mpz_t(),Z(Q).get_mpz_t()))abort();
  for(I t:pre)offset[j][t%p].push_back((t/p)*v.get_si()%Q);
 }
 for(int r=0;r<19;r++){
  Z a=0; I count=0;
  for(I t:sums)if(t%p==r){
   a|=rot(good,(t/p)*inv.get_si()%H,H);
   ++count;
   if(a==full)break;
  }
  mx=std::max(mx,count);
  miss+=H-mpz_popcount(a.get_mpz_t());
  for(I i=mpz_scan0(a.get_mpz_t(),0);i<H;i=mpz_scan0(a.get_mpz_t(),i+1)){
   for(I j=0;j<p;j++){
    unsigned need=(1u<<19)-1;
    for(I t:offset[j][r]){
     I base=(i+Q-t)%Q;
     for(unsigned bits=need;bits;bits&=bits-1){
      int k=__builtin_ctz(bits);
      I pos=base+k*H;
      if(mpz_tstbit(orig.get_mpz_t(),pos<Q?pos:pos-Q))need^=1u<<k;
     }
     if(!need)break;
    }
    if(need)++fail;
   }
  }
 }
 printf("%ld %d %d %ld %ld %ld %ld\n",m,side,extra,holes,mx,miss,fail);fflush(stdout);
}
int main(int argc,char**argv){
 int extra=argc>1?atoi(argv[1]):-1;
 #pragma omp parallel for schedule(dynamic)
 for(int i=0;i<722;i++)run(1+i/2,i%2,extra);
}
