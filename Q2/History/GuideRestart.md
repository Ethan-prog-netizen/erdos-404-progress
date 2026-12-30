# Erdős 404 · Question 2 · Exact density at superlogarithmic gain

Project T • 29 December 2026

**Start with Restart.md and Exceptions.md.** The baseline definitions and earlier results are in Distribution.md and AllPrimes.md. The previous question about the largest fixed multiplier now has an answer on the range described below.

For each prime $p$ let $\beta_p$ be the limiting fraction of starts passing the congruence test at all finite precisions, i.e. the infimum of the finite fractions. The threshold is measured above the valuation of the initial factorial. Absolute starts sampled at different bounds may differ.

| Result | What has been checked |
|---|---|
| Exact fraction $\beta_p$ for every fixed positive integer multiplier of the digit length | Lean proves the implication from positive full-tail density, the cases $11\le p\le127$ and the range $\log p\ge10^{20}$. Restart.md gives a written proof for all $p\ge131$. |
| A nondecreasing multiplier diverging to infinity with the same limiting fraction | Lean on the same formal range, with no prescribed speed. |
| Explicit gain $\lfloor(\log_pY)^{1+\gamma_p}\rfloor$, where $\gamma_p=1/(16384(\log_2 p)^2)$ | Written argument for $p\ge11$ in Restart.md, Sections 5 and 6. Independent review is needed. |
| First-level asymptotic $1-\beta_p\sim 1-d_p(1)$ | Lean proves the relative inequalities for every positive tolerance. Higher-order arithmetic expansion in Exceptions.md is written only. |
| Prime classification for positivity of $\beta_p$ | The earlier AllPrimes.md gives a written argument. A full uniform Lean proof above the finite range is still missing. |

**Open here.** For 3, 5 and 7 we have positive survival and exact density at the digit length plus a slowly growing offset. No argument here determines whether every fixed multiplier retains that density at these three primes. At 2, every divergent gain threshold has limiting fraction zero. For large primes the finite arithmetic counts in Exceptions.md still require analysis to obtain a simpler equivalent. There is no claim of an optimal rate for growing thresholds or an answer about infinite gain at a prescribed start.

## Lean map

In the namespace Erdos404.Restart the main declarations are as follows.

| File | Declarations |
|---|---|
| Q2Restart.lean | Full, floorDen, extend, run, budget, all_multipliers, positive_of_blocks |
| Q2Cases.lean | pairCase, largeCase, casesPositive, exactGain |
| Q2First.lean | firstApprox, relative |
| Q2Growing.lean | supported, growing, superlog |

The source closure includes 196 project modules, plus the root import and AuditRestart.lean. The build used Lean 4.33.1 with local packages at the pinned revisions. The archive uses Git dependency locations. External packages and compiled objects are omitted. From the extracted root run

~~~sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build Erdos404.Q2Growing
lake env lean AuditRestart.lean
for m in Q2Restart Q2Cases Q2First Q2Growing
do
  LEAN_NUM_THREADS=1 lake env leanchecker -v Erdos404.$m || exit 1
done
python3 first_rows.py --test 11 131 503 --depth 2
~~~

Verification/build.txt contains the combined build and theorem audit. Verification/replay.txt records separate successful kernel replays. row_checks.txt contains independent arithmetic checks and examples. Earlier guides in Notes reflect the original packages. Neither kernel replay nor finite calculations certify the additional written arguments.
## Attribution

This project builds on work by Nathan Durfee, Jacob Branch and Cinna Davis with OpenAI Codex. See also the [earlier Branch announcement](https://github.com/AstroCat93/erdos-404-research/issues/3) concerning odd primes. No priority claim is made. The scope is Question 2. Nothing in this package establishes infinite gain for a prescribed positive integer.
