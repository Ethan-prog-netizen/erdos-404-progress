# Erdős 404, Question 2 at 7

Read Seven.md for the research draft. The Lean target covers the core estimates in sections 1 and 3. Sections 2 and 4 and their assembly remain written mathematics. The exact declaration of decay7 is in Q2-Seven-Core-build.txt. Its hypotheses concern a capped residue class. It is not itself a measure theorem.

## Reproduce

Use Lean and Mathlib 4.33.1. Run from this directory with Git dependencies available.

    lake exe cache get
    LEAN_NUM_THREADS=2 lake build Erdos404.P7Decay
    lake env lean Audit7.lean
    python3 verify7.py

The build used a local checkout of dependencies. The archive restores the pinned Git manifest. The 40 project modules include 10 P7 files. The log records axiom reports, type checks and SHA-256 hashes. Python checks small instances and constants independently and supplies no hypotheses to Lean.

## Reading order

P7Words and P7Root establish the split and root permutation. P7Collision, P7Fourier, P7Step and P7Iter control the main group. P7Digit, P7Energy and P7Tight handle the partner group. P7Decay combines the estimates. These files build on the project's translation argument and the earlier work at 11 and 13. No priority claim is made.
