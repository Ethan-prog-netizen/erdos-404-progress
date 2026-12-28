# Erdős 404, Question 2 — Explicit odd primes

This is a focused build of three new modules with their 12 unchanged project dependencies. It uses the handoff's base cb18f099bd2f14652d5fee4e16c185cb12917447. The new modules implement an independent route from that base. The Part XXIII draft sources were unavailable.

Use Lean and Mathlib v4.33.1. The manifest here uses the original Git dependencies instead of the local build machine's path overrides.

    lake exe cache get
    lake build Erdos404.ConcreteSurvival
    lake env lean AuditQ.lean

## Theorems

The list in ConcreteSurvival consists of all 22 primes from 29 through 127 inclusive. For each of these primes let c(p) = (2p−57)/(2p²).

* levels gives |KpMod p M| / p^M ≥ c(p) for every natural M.
* positive gives 0 < c(p) ≤ mass p. The Lean definition of mass is the infimum of the normalized level counts. In the usual Haar interpretation, the cylinders are nested by reduction of witnesses, each level has exactly the displayed normalized measure, and continuity from above identifies the infimum with the measure of their intersection. The measure-theoretic identification is explanatory and uses no Lean MeasureTheory import.
* integer_density gives at least c(p)/p of the starts 1 ≤ a ≤ Y with gain at least floor(log_p Y), for every positive integer Y. It is stated via HasFactSumDiv so that it includes starts of infinite gain. The proof samples one complete period and uses the last residue to represent zero by a positive integer.

For p = 29 the constants are 1/1682 and 1/48778. They are lower bounds. They give no fixed positive integer start at which every gain is attained.

## Why the estimates work

ExplicitWords uses a circular bit shift for each available rising product modulo p². The soundness proof recovers a subset from any set bit. Two disjoint segments each cover every residue, certified in the kernel. The segments for p = 29 have lengths 13 and 13.

ExplicitTail adapts OddPrimeTailEngine and OddPrimePositiveMeasure. For B ≥ 7 the small case n ≤ 8(B+1) includes all n through 64. This allows charging at most max(0, floor(log₂ n)−5) recursive levels. For k ≥ 754 use B = ceil(2(floor(log₂ k)+1)/3). Then p^B ≥ k³ and ITail ≤ p^(−k/4). The initial cutoff is 26p at H = 1. The exceptional fractions are bounded by 26/p for early jumps, 1/p for late jumps, 1/(2p) for the Fourier test, and 1/p for the nonunit exclusion. Choosing the starting residue −2 and the prefix 1+(−2+1) = 0 costs one factor 1/p. This yields c(p).

The 22-prime result leaves open other primes outside the list under this argument. The handoff's stronger integer growth multipliers and polynomial all-primes cutoff are separate targets. Question 3 is paused.

## Provenance

The project builds on the problem of Erdős and Graham, Lin's work, and contributions discussed in the base project by Tao, Kitamura, Durfee, Branch and Davis–Codex. The original project modules retain their attribution. No priority claim is made.
