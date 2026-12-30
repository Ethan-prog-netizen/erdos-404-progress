# Surviving starts at 19 via simple roots and sparse prescribed digits

This is a mathematical argument with finite computational inputs. The tree and dimension proof have not been formalized in Lean. No claim of priority is intended.

Let p = 19, P_i(X) = (X+1)…(X+i), P_0 = 1. Let K consist of p-adic starts x for which some choice of zero-one coefficients gives

    1 + sum_{i≥1} e_i P_i(x) = 0.

Every such x reduces to a surviving residue at every level M in the project's KpMod definition. Indeed P_i is zero modulo p^M once i ≥ pM. In particular a dimension lower bound here applies to actual infinite witnesses.

## Bounds

For unrestricted witnesses the construction gives

    dim_H K ≥ 1 − 19^(-7) = 0.99999999888127…

For either fixed half of the tail, separately, it gives at least 1 − 19^(-5). Here positions from 25 onward are restricted to offsets 0 through 8, or 9 through 18, in each successive row of 19. The initial polynomial is common to both constructions. They need not produce the same x. Using only the earlier kernel-verified local tables gives 1 − 19^(-6) unrestricted and 1 − 19^(-4) for either half.

## Local inputs

At boundary i write s=x+i and V=v_p(P_i(x)). The next d rows have terms P_i(x)P_l(s) for 0 ≤ l < dp. The endpoint is s+dp with valuation j. Only the final multiple of p in the block can have valuation above one. The block increases V by d−1+j.

Use a cap J. For the unrestricted construction take J=6, d=2 for j≥2 and d=1 otherwise. At jumps 2 through 5 use the earlier two-row tables (FiveRows in the previous GainAtlas project, repeated in Six19). For jumps at least 6 use six.cpp. These give all residues modulo p^(d−1+min(j,J)). The same holds for one row by the single-row theorem. The finite test at level r=min(j,J) only needs the endpoint multiplier modulo p, because the modulus is p^(r+1). The multiplier zero is represented by p.

For the fixed half take J=4 and d=min(j,4). Use the earlier split tables for d≤3 and standard.cpp for d=4. At each d the endpoint is divisible by p^d, and the start modulo p^(2d−1) depends only on the multiplier modulo p^(d−1). The alternative split in uniform.cpp works too if the restriction is changed at the second row of each four-row block. For the versions with lower caps, simply stop the tables one level sooner. These polynomial congruences apply over the p-adic integers by reduction to nonnegative representatives.

## Construction

Begin at x=70 mod 361 with F=1+P_1+P_2+P_3+P_4 and i=25. Direct substitution gives F(70)=27993384 divisible by 361 and F'(70)=18 mod 19. The factors at positions 6 and 25 have valuation one. Hence V=2. Every term added later has derivative zero modulo p, since it contains at least two factors divisible by p. Thus all partial polynomials retain a unit derivative.

At a node we have a cylinder modulo p^V on which F vanishes modulo p^V, with the valuation V of P_i fixed. Schedule blocks by reserving the d rows immediately before each endpoint of valuation j≥2, filling other places with single rows. These reservations cannot overlap since high endpoints are 19 rows apart and d≤4. The first high endpoint is at index 291. At each step one only needs to inspect the next four endpoints. An endpoint farther away cannot reserve the current row. Inductively the current boundary never lies inside a reservation.

The guard below ensures these valuations are known throughout the cylinder. Put b=d−1+min(j,J) and D=max(j−J,0). For each extension to precision V+b choose one allowed subset of this block cancelling F there. Indeed division by p^V leaves a unit P_i/p^V and the required residue is covered. Fix the resulting polynomial on this child. It has a unique extension as a root to precision V+b+D by simple-root lifting. Explicitly each extra digit t changes the next quotient by tF' modulo p. This reaches exactly the next boundary valuation. Distinct children are disjoint since their first V+b digits were distinct. The choice of subset may depend on the child.

## Guard against exceptional valuations

Number the blocks n=1,2,… and denote the precision before block n by V_n. At powers of two n prescribe the digit at position V_n to be 1 (units at position zero), trimming one free digit among the b digits just offered. This only costs O(log N) digits in N blocks.

For n=1 the lookahead ends at index 101 and no x+i there vanishes modulo 361. For n>1 let t be the largest power of two strictly smaller than n. All indices examined through block n are at most 25+76n ≤ 25+152t < 19^(t+1) ≤ 19^V_t. The guard at V_t prevents x+i from vanishing modulo 19^(V_t+1) for these positive indices. Indeed adding i can carry at most one into that digit. Its valuation is therefore at most V_t < V_n. This proves the lookahead assertion inductively.

Let L_N be the number of rows consumed in N blocks, between N and 4N. Let A_N be the largest valuation at indices 1 through the final boundary. Uniformly A_N=O(log(N+2)). To see this, choose the smallest power of two t with 19^(t+1)>25+76N. For large N, t=O(log N) and t<N. The same guard gives A_N≤V_t. Counting multiples of each power in an interval gives

    V_(N+1) ≤ 2 + 4N·19/18 + A_N.

Consequently V_n=O(n) by strong induction, using t≤N/2 for large N and enlarging the constant for initial indices. Substitution gives the asserted logarithmic bound.

## Counting and dimension

Across the 19L_N consecutive new factors, the number divisible by p^k differs from 19L_N/p^k by at most one. Truncating at A_N costs O(1) in the geometric main term because p^(A_N+1)>19L_N. Every factor of valuation above J is a reserved endpoint. Hence uniformly on all paths,

    V_(N+1) = 2 + 19L_N/18 + O(log(N+2)),
    sum D   = 19L_N/(18·19^J) + O(log(N+2)).

Assign equal conditional mass to the children at every node. At precision V_(N+1) the negative base-19 logarithm of a path cylinder's mass is V_(N+1)−2−sum D minus the number of guard digits. Every next precision increment is O(log(N+2)). Thus at arbitrary precision M every occupied cylinder has mass at most

    19^(-(1−19^(-J))M + O(log(M+2))).

Indeed along a chosen path the cylinder is contained in the preceding completed node. The constants are uniform. The nested construction yields a probability on K since indices tend to infinity and partial sums vanish to increasing precision. For every exponent below 1−19^(-J), the cylinder estimate bounds mass by a constant times diameter to that exponent. Summing over covers proves the Hausdorff claim. It also gives at least 19^((1−19^(-J))M−O(log(M+2))) surviving residues at level M.

This leaves a linear loss in the logarithmic count. Even dimension one alone would not imply positive Haar measure. The argument supplies neither positive measure nor a fixed positive integer with infinite gain.
