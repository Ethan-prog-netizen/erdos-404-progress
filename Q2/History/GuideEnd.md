# Erdős 404 · Question 2 · Positive survival at 3

The endpoint module is Erdos404/P3Endpoint.lean. Verified3.md explains the proof and the distinction between a uniform proportion of varying starts and an unbounded gain at one fixed integer.

The archive contains all 74 project modules in the dependency closure, including 31 P3 modules, with the pinned Lean 4.33.1 toolchain and Lake manifest. External packages, including mathlib, are fetched separately by Lake. This is a focused project. If adding the proof to a larger project, preserve its existing umbrella import file and add the import Erdos404.P3Endpoint.

## Verification

From the extracted directory with Lean and Lake available, run

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build Erdos404.P3Endpoint
lake env lean AuditEnd.lean
lake env lean CheckThree.lean
python3 verify3.py
```

The first build can take several minutes. For kernel replay of the prime-3 modules, run

```sh
xargs -n 3 lake env leanchecker -v < p3modules
```

The local Lake build and axiom reports are in build.txt. CheckThree.lean restates the integer result directly with factorials and a finite set of strictly larger indices. Its output is in statements.txt. The replay log records a second check by Lean's own kernel against the compiled imports. The Python checker uses direct enumeration for finite sanity checks. These checks do not constitute external mathematical review.

## What the final statements mean

All four names below are in Erdos404.Three. The auxiliary name lower3 takes an integer K and returns (5/8) divided by 3 to the power K+1. The endpoint uses K = 2147483648.

- level3 gives a uniform positive lower bound for each finite precision.
- positive3 gives strict positivity of the infimum of the finite fractions.
- cover3 gives the same lower bound for the infimum of countable cylinder covering costs of coherent survivors.
- integer3 gives at least half that lower bound as a proportion of positive starts up to any Y ≥ 1. The gain beyond the valuation of the initial factorial is at least the integer logarithm of Y to base 3.

The former local estimate LocalLift is proved by lift3. The arithmetic inputs to fullMoment are supplied by moment_bound. The endpoint has no remaining hypotheses about collision counts, roots, moments, Fourier estimates or exceptional sets.
