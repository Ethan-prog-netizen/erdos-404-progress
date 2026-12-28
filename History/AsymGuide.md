# Positive measure at 17 and 19

Start with PositiveMeasure17-19.md for the mathematical argument, including its scope and the exact division between Lean and paper verification. The main Lean import is Erdos404.SparsePartner. This project uses Lean and Mathlib 4.33.1. It includes the full 17-module project import closure. The verification machine used local dependency paths, replaced here by the project Git manifest.

    lake exe cache get
    LEAN_NUM_THREADS=1 lake build Erdos404.SparsePartner
    lake env lean AuditS.lean
    python3 verify_asym.py

The Python 3.10+ verification uses only the standard library. The log includes source hashes. The proof depends on the prior project's OddPrimeTailEngine and ExplicitWords, and uses DenseEnergy from the earlier jump analysis.
