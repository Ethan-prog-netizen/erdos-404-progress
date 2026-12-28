# Erdős 404, Question 2 at 11

Read Survival11.md first. The estimate 117/2000 is a written proof with exact arithmetic checks. The four P11 modules formally prove core lemmas only. There is no end-to-end Lean theorem of positive mass at 11 in this package.

From the archive root with Lean and Mathlib 4.33.1 and Python 3.10+ run

    lake exe cache get
    LEAN_NUM_THREADS=2 lake build Erdos404.P11Mixed
    lake env lean Audit11.lean
    python3 verify11.py

The build used the project's local dependency checkout. The archive restores its Git manifest. It includes all 23 project modules in the import closure, a build log with hashes, and the independent arithmetic test. The supplied project at cb18f099 and the preceding P13 work provide the translation and derivative method. This package adapts their proofs. No priority claim is made.
