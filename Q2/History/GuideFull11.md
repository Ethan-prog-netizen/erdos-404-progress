# Erdős 404, Question 2 at 11

This archive contains the complete Lean import closure for Erdos404.P11Cover, with 21 P11 modules and 19 supporting project modules. It supersedes the earlier 11-adic draft. The improved numerical constants and their proofs are internal to Lean.

## Reproduce

From this directory with Lean 4.33.1 and Mathlib 4.33.1, run

    lake exe cache get
    LEAN_NUM_THREADS=2 lake build Erdos404.P11Cover
    lake env lean AuditFull11.lean

For a separate exact arithmetic check, run

    python3 verify_full11.py

Python 3.10+ suffices. The Python script supplies no hypotheses to Lean. The recorded build used the project’s existing local dependency checkout. The archive restores its pinned Git manifest. The log includes the final types, axiom reports, import check and SHA-256 checksums of the 40 project modules.

## Review

Read Verified11.md for the argument. Within Erdos404.Eleven, start with level11, positive11 and integer11 in P11Survival. Theorem simultaneous in P11Coherent obtains a single binary sequence valid at every precision. Theorems outer_eq and cover11 in P11Cover connect the result to countable covers.

The proof builds on the supplied project at cb18f099, especially its OddPrimeTailEngine translation and derivative method, and adapts the earlier 13-adic proof. It uses the three-choice construction from the previous 11-adic draft. No priority claim is made.
