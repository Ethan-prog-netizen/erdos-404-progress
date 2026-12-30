# Erdős 404, Question 2 at 5

Read Five.md first. This is a research draft plus a Lean-checked core. Section 7 records what the Lean files cover. No final level5 or integer5 theorem is claimed in this build.

## Reproduction

From this directory with Lean and Mathlib 4.33.1, run

    lake exe cache get
    LEAN_NUM_THREADS=2 lake build Erdos404.P5Lift
    lake env lean Audit5.lean
    python3 verify5.py

The recorded run used the existing local dependency checkout. The distribution restores its pinned Git manifest. The 42 project modules include the nine new P5 modules. Mathlib and build caches are external. The Python checks require Python 3.10+ and supply no inputs to Lean.

## Proof map

- P5Words and P5Root construct the alphabet and normalized equation.
- P5Step, P5Iter, P5Tight and P5Decay prove the energy estimate. The proof adapts the earlier translator and collision lemmas from the project at 7.
- P5Prefix bounds the number of draws hitting a given residue.
- P5Lift proves the product congruence and the permutation used for averaging.
- P5Variation proves two inequalities for mixtures and averages.

To add this work to the earlier Question 2 archive, the nine Erdos404/P5*.lean files are the new sources. Keep the earlier root import file and add import Erdos404.P5Lift to its imports. Audit5.lean is a separate check. This package also builds on its own with the pinned dependencies.
