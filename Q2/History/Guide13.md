# Erdős 404, Question 2 at 13

This focused package contains all 33 project modules needed to build Erdos404.P13Cover, including the 16 P13 modules. The project at cb18f099 supplied the original translation and derivative method in OddPrimeTailEngine. This extension adapts that method and the earlier asymmetric construction at 17 and 19. No priority claim is made.

With Lean and Mathlib 4.33.1, run from the extracted directory

    lake exe cache get
    LEAN_NUM_THREADS=2 lake build Erdos404.P13Cover
    lake env lean Audit13.lean
    python3 verify13.py

The build log comes from the local dependency checkout. The archive restores the project's Git manifest for installation elsewhere. The Python 3.10+ check is independent of Lean and includes a separate exploration at 11. The proof at 13 uses no Python assumptions.

In Erdos404.Thirteen, start with level13, positive13, integer13 and cover13. Theorem simultaneous gives a single coherent binary witness for each surviving start. Theorem outer_eq identifies the normalized cylinder covering mass with the infimum over levels. The log includes axiom checks and module hashes. Survival13.md explains the estimates and the limits of the result.
