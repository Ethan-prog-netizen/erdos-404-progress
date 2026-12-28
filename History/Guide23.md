# Erdős 404, Question 2. Survival at 23

This focused Lean 4.33.1 project includes 12 unchanged dependencies from Ethan-prog-netizen/erdos-404-progress at cb18f099, the prior ExplicitWords module, and four new modules. Use the supplied Git manifest with Mathlib 4.33.1. The build machine used local dependency paths.

    lake exe cache get
    lake build Erdos404.Survival23
    lake env lean Audit23.lean
    python3 explore19.py

## What the proof gives

For each prime from 23 through 127 inclusive put c(p) = (2p−45)/(2p²). The set of primes is an explicit list in Survival23. The theorem levels proves that at every M the fraction of surviving residues modulo p^M is at least c(p). The theorem positive proves the same bound for the infimum over M. The usual identification with Haar measure follows by continuity from above applied to the nested cylinders. This last interpretation is outside the Lean proof.

The theorem integer_density proves that for every positive Y, the fraction of integer starts 1 ≤ a ≤ Y achieving a factorial sum divisible by p^(v_p(a!)+floor(log_p Y)) is at least c(p)/p. This uses the first full period of length p^floor(log_p Y). In particular for p = 23, the bounds are 1/1058 and 1/24334. No fixed start is obtained for all M.

## Two changes in the proof

1. SwappedWords interchanges indices 10 and 14 in the row of 23 rising products at −23. The first 11 positions and the remaining 12 now independently generate every residue mod 529 by subset sums. The proof uses kernel reduction and proves soundness by recovering a subset from a set bit. This supplies the pair required by the Fourier argument.
2. NarrowTail sets K=20p for H=1. With n=floor(log₂ k), take B=max(7,ceil(2(n+1)/3)). Then k³ ≤ p^B. For each recursive size m ≤ k we can pay the factor m² from p^B. This makes the cost per recursive level 6B in the exponent, in addition to the separate linear term. The recursion stops after at most max(n−5,0) levels. For k≥460 the overhead 16B+16+6B(n−5) is at most 0.58k. Including the linear term 8k/p leaves ITail ≤ p^(−k/16) ≤ (7/8)^k. Summing and applying the unit and jump exclusions costs at most (20+1+1/2+1)/p. The starting class −2 costs a further factor of 1/p in the surviving fraction. For 29 the previous 1/1682 bound improves to 13/1682.

## Exact scope of the obstruction

SupportBarrier proves in Lean that the union of indices used by one uniform family has at least p² subsets. The two supports are disjoint. Thus if 2^floor(p/2) < p² the required pair cannot exist. In particular at 17 one side has at most eight indices, giving only 256 subsets for 289 residues.

At 19 a smaller support has at most nine indices. It can be extended to nine without losing any residue. The included Python script checks all 92,378 nine-element supports. The maximum coverage is 339 of 361. This exhaustive calculation is independent of Lean. Each output row gives the prime, number tested, best smaller coverage with its indices, best minimum coverage of the two sides with indices, and best smaller coverage subject to full coverage on the larger side with indices. The script uses risingProd(−p,i) = (−1)^i (p−1)!/(p−1−i)!.

The obstructions apply to a single row split into two disjoint fully uniform families. They give no upper bound on the survival measure. A next approach is to group rows or allow nonuniform weights. Question 3 remains paused.

The project follows Erdős and Graham's question and the prior work acknowledged in the base project, including Lin, Tao, Kitamura, Durfee, Branch and Davis–Codex. No priority claim is made.
