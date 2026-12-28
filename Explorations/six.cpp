#include <gmpxx.h>
#include <cstdio>
using Z=mpz_class;
using I=long;
static_assert(sizeof(I)>=8);
int main(){
 constexpr I q=893871739,p6=47045881;
 #pragma omp parallel for schedule(dynamic)
 for(I m=1;m<=19;m++){
  I s=m*p6-38,x=1;
  Z z=1,a,b;
  for(I i=0;i<38;i++){
   mpz_mul_2exp(a.get_mpz_t(),z.get_mpz_t(),x);
   mpz_fdiv_r_2exp(a.get_mpz_t(),a.get_mpz_t(),q);
   mpz_fdiv_q_2exp(b.get_mpz_t(),z.get_mpz_t(),q-x);
   z|=a; z|=b;
   x=(x*(s+i+1))%q;
  }
  printf("%ld %ld\n",m,q-(I)mpz_popcount(z.get_mpz_t()));fflush(stdout);
 }
}
