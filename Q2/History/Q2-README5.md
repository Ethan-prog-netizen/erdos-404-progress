# Erdős 404 • Question 2 • Project T

This archive consolidates the Question 2 work in one Lean project. The last completed target is the unconditional survival theorem at 5. Read **Notes/Verified5.md** and **Erdos404/P5Survival.lean** first. Earlier status notes in History describe their original milestones. Use this index for current status.

## What is proved

Let $f(a,p)$ be the supremum of the attainable valuations of sums of distinct factorials beginning with $a!$. At precision $m$, write $d_p(m)=|K_p(m)|/p^m$ for the fraction of starts modulo $p^m$ attaining gain at least $m$ above $v_p(a!)$. The integer column bounds the fraction among $1\le a\le Y$ with gain at least $\lfloor\log_p Y\rfloor$, for every positive integer $Y$. The bounds in the table hold simultaneously as numerical inequalities. Witnesses may depend on precision and on $Y$.

| Prime | Lower bound on every $d_p(m)$ | Integer lower bound | Lean namespace within Erdos404 |
|---|---|---|---|
| 5 | $19/(20\cdot5^{48940})$ | $19/(40\cdot5^{48940})$ | Five |
| 7 | $1/(2\cdot7^{41002})$ | $1/(4\cdot7^{41002})$ | Seven |
| 11 | $21/250$ | $21/500$ | Eleven |
| 13 | $11/80$ | $11/1040$ | Thirteen |
| 17 | $9/100$ | $9/1700$ | Survive |
| 19 | $27/125$ | $27/2375$ | Survive |
| Every prime from 23 through 127 | $(2p-45)/(2p^2)$ | $(2p-45)/(2p^3)$ | Survival23 |

For 5, 7, 11, 13, 17 and 19, use level, positive, integer and cover followed by the prime, for example Seven.integer7. The 5-adic constant is lower5 48939. The 7-adic constant is lower7 40999. The formal measure statement uses countable covers by residue classes with compatible starts. The usual interpretation in terms of Haar measure follows by continuity from above. For 23 through 127 use Survival23.levels, positive and integer_density. ConcreteSurvival records the earlier argument at 29 through 127.

## Other results and where to find them

- At 2, PowerSavingPrimeTwo and FractalDimensionPrimeTwo give density decay, integer counting and size estimates for the exceptional set. These modules belong to the original project.
- For each fixed positive $\varepsilon$, for all sufficiently large primes and every $m\ge1$, the base theorem OddPrimePositiveMeasure.KpMod_density_lower_bound_explicit gives $1-p^{-1+\varepsilon}\le d_p(m)\le 1-1/p$. See also SuperpolyFixedStart for fixed-start results.
- FirstGaps.classify17 on $1\le a<17$ gives zero at 12, 13, 14 and 16, and at least 1,508,597 elsewhere. FirstGaps.classify19 on $1\le a<19$ gives zero at 14, 15, 16 and 18, and at least 2,613,659 elsewhere. GainAtlas, JumpEnergy19, Uniform19 and Fibre19 collect block certificates and intermediate estimates.
- The 23 files beginning with P5 prove the result at 5. The formal argument uses a pair count to identify the variance of the change between successive precisions. P5Survival proves lift5, closing the hypothesis in P5Endpoint. See Checks/verified5-build.txt for the separate build and audit.
- The 19 files beginning with P7 include the mixed Fourier estimate and the nine modules that finish its application. P7Bad and P7Probability bound the mass of exceptional roots by 11/24. P7Survival proves retention7 and supplies it to the conditional results of P7Endpoint. The strengthened cutoff starts at 41000. No extra mathematical hypothesis is required by level7, positive7, cover7 or integer7.

## What is still open in this programme

1. Determine the survival behavior at 3. The estimate at 5 relies on both the number of distinct codes modulo 25 and their balance modulo 5. A replacement estimate is needed for 3.
2. Bridge the range above 127 and below the unspecified sufficiently-large-prime threshold, or give a uniform theorem.
3. Obtain sharper distributional and upper bounds for the gain and distinguish typical from exceptional integer starts. Positive measure alone cannot settle infinite gain at a fixed positive integer. A complete description of $f(a,p)$ remains open in this work.

## Reproduce the checks

Use Lean 4.33.1 and Mathlib 4.33.1. From this directory, with access to the pinned dependencies, run

    lake exe cache get
    LEAN_NUM_THREADS=2 lake build Erdos404
    lake env lean AllQ2Five.lean
    sha256sum -c SHA256SUMS

Erdos404.lean imports all 13 entry modules. AllQ2Five.lean adds the audit and type checks. The recorded run built those entry modules together, then checked AllQ2Five.lean. It used the existing dependency checkout and reused compiled modules. The distributed manifest pins Git dependencies. Mathlib and binary caches are external. The build transcript in Checks/combined-build.txt includes 504 axiom reports, counting repeats. These use only propext, Classical.choice and Quot.sound. No externally computed table is assumed in the new theorems.

Run the optional arithmetic checks with Python 3.10 or later from the Checks directory.

    python3 verify_verified5.py
    python3 verify_final7.py
    python3 verify_full11.py
    python3 verify13.py
    python3 verify_asym.py
    python3 verify19.py

The recorded results are in Checks/checks_verified5.txt and Checks/checksAll.txt. Explorations contains additional searches and C++ programs. History retains milestone notes, older proofs and logs, some using the earlier filenames. The consolidated project supersedes their installation instructions.

## Provenance

Based on Ethan-prog-netizen/erdos-404-progress at cb18f099bd2f14652d5fee4e16c185cb12917447. The module index records the 15 files matching that base and the 141 other project files. Original acknowledgements are retained in the sources and historical guides. Q3TransferAndL2 is a shared dependency. Separate Question 3 investigations have been excluded. No claim of priority or of a complete solution of Question 2 is made.
