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
 Z full=(Z(1)<<H)-1, good=full;
 for(int i=0;i<19;i++){good&=z;z>>=H;}
 I holes=H-mpz_popcount(good.get_mpz_t()),mx=0,miss=0;
 for(int r=0;r<19;r++){
  Z a=0; I count=0;
  for(I t:sums)if(t%p==r){
   a|=rot(good,(t/p)*inv.get_si()%H,H);
   ++count;
   if(a==full)break;
  }
  mx=std::max(mx,count);
  miss+=H-mpz_popcount(a.get_mpz_t());
 }
 printf("%ld %d %d %ld %ld %ld\n",m,side,extra,holes,mx,miss);fflush(stdout);
}
int main(int argc,char**argv){
 int extra=argc>1?atoi(argv[1]):9;
 #pragma omp parallel for schedule(dynamic)
 for(int i=0;i<722;i++)run(1+i/2,i%2,extra);
}
