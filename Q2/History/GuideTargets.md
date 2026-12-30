# Erdős 404 · Question 2 · Targets 1–3

Project T • 28 December 2026

Read AllPrimes.md for the uniform argument and Distribution.md for the precise limit, optimal density and exceptional fractions. The finite survival fraction is the proportion of start residues that allow an extra k powers of the prime. Its infimum is denoted by mass in Lean. Compactness and continuity from above identify it with normalized Haar measure as explained in AllPrimes.md.

| Target | Result | Verification |
|---|---|---|
| 1. Prime classification | Positive survival for all odd primes and zero at 2 | Written proof. Lean covers 2, the small primes and the new balanced construction. The general root and Fourier argument still needs formalization and review. |
| 2. Exact integer density | At the digit threshold the limiting fraction equals mass for every prime. Fixed shifts and sufficiently slow growing shifts also work. | Lean in Q2Limits and Q2Sharp |
| 3. Growth and exceptions | Maximal density for divergent thresholds, a growing offset and matching large-prime exponents across a range of multipliers | Partial. Lean in Q2Sharp and Q2Defect. Additional written estimates in Distribution.md. The optimal multiplier and precise exceptional asymptotic remain open here. |

## Reproduction

The archive includes the 192 project modules imported by or equal to Erdos404.Q2All, the project entry file, an audit, pinned dependency metadata and the Lean 4.33.1 toolchain identifier. External packages and compiled objects are omitted. From the extracted directory with Lean and Lake installed run

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build Erdos404.Q2All
lake env lean AuditCombined.lean
for m in Q2Words Q2Limits Q2Sharp Q2Defect
do
  LEAN_NUM_THREADS=1 lake env leanchecker -v Erdos404.$m || exit 1
done
```

The local build used the packages already present at the pinned revisions. The distributed manifest uses their Git locations. Verification/build.txt contains the local Lake build and theorem audit. Verification/replay.txt records the successful separate kernel replays of the four new proof modules. The umbrella file only imports modules. Lean checks the formal declarations, including the infimum formulation of mass. It does not check the full written arguments in these notes. Earlier guides in Notes describe individual primes and reflect their own dates and original packages.

## Attribution

This project builds on work by Nathan Durfee, Jacob Branch and Cinna Davis with OpenAI Codex. See also the [earlier Branch announcement](https://github.com/AstroCat93/erdos-404-research/issues/3) concerning odd primes. No priority claim is made. The scope is Question 2. Nothing in this package establishes infinite gain for a prescribed positive integer.
