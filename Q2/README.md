# Erdős 404 · Question 2 · Project T

**Review edition, 30 December 2026.** This package studies how the largest attainable exponent f(a,p) varies with the starting factorial and the prime. It comprises a Lean project, written research arguments and reproducible finite computations. Different primes can use different witnessing sums.

## Start here

Read [the new paper](Push/Results.md) for the exact small-gain theorem, the uniform gap estimate, the growing joint law and Gaussian fluctuations. The paper is self-contained about the new deductions and identifies the earlier inputs. The threshold at which its uniform large-prime estimates start is extremely large. The product law concerns capped gains. It does not identify a positive probability of infinite gain at ordinary integers.

Put $g_p(a)=f(a,p)-v_p(a!)$. For any prime, gain zero is decided in the first row. We also classify gain one at every prime. At sufficiently large primes we classify every exact gain k through $\lceil\log p/(100\log\log p)\rceil$. In this range all starts with exact gain k lie in the last p residues modulo $p^{k+1}$. One test per residue gives the complete list. For instance at 3 the gain is zero precisely at $2\bmod 3$ and one precisely at $6\bmod 9$.

A proposed statistical answer to Q2 goes further. For all primes up to $\exp((\log Y)^{1/6})$, take the **same** uniformly sampled start through Y. Cap each gain at the threshold in Section 2 of the paper. The entire vector approaches the independent product of its local capped laws in total variation. This statement has a written proof for review. It would settle a specific distributional formulation, while leaving the behavior of the largest uncapped gains unresolved.

## Evidence and reading order

| Component | What to read | Status |
|---|---|---|
| New exact classes and restarts | [Small-gain proof](Push/Results.md), [Lean exact criterion](Lean/Erdos404/Q2ExactClass.lean), [restart](Lean/Erdos404/Q2UniformRestart.lean), [location](Lean/Erdos404/Q2SmallGain.lean) | Seven new theorems checked and kernel-replayed. The first-row formula, explicit range deduction and probabilistic consequences are written mathematics. |
| Baseline and limits | [Distribution](Lean/Distribution.md), [restart theory](Lean/Restart.md), [exceptional fractions](Lean/Exceptions.md), [typical primes](Lean/TypicalPrimes.md) | Mixed. See the theorem references and status notes in each file. |
| Above digit length | [Verified endpoints](Lean/VerifiedBeyond.md), [chart analysis](Lean/LocalDensity.md) | Positive lower bounds at 3, 5 and 7 in Lean. Stronger analytic limits are separate. |
| Prime 2 and odd primes | [Foundation paper](History/Foundation-paper.md), [all primes](Lean/AllPrimes.md), [proof notes](Lean/Notes) | Lean results include density decay at 2 and specified positive-survival ranges. All-odd-prime coverage also uses written arguments. |
| Prime 3 | [Latest argument](Analysis/Three/README.md), [adaptive counts](Analysis/Three/Adaptive/README.md), [earlier energy method](Analysis/Three/Adaptive/Sharp/README.md) | Proposed limit through $1.3679\log_3Y$ with $Y^{0.35356}$ witnesses on the qualifying set. Analytic steps need independent review. |
| Prime 5 | [Self-audit](Analysis/FiveAudit/README.md), [proof](Analysis/FiveAudit/Five/README.md) | Proposed polynomial range with exponent $10^{-18}$. |
| Primes at least 7 | [Power blocks](Lean/PowerBlocks.md) | Proposed polynomial range for every fixed prime at least 7. |
| History | [Earlier documents](History), nested earlier proofs in Analysis | Earlier milestones and experiments, including superseded results. Older status statements apply to their own versions. |

## What remains

The written joint laws require independent review. The full analytical arguments above the Lean endpoints have not been formalized. The polynomial-gain question at 3 remains open here. For the actual triple-energy test the bounds are $27.5<G<1.3\times10^9$ and the sufficient target is $G\le42$. The $27.6$ obstruction under Sharp/Obstruction concerns a different, larger coefficient. Polynomial growth in Y is a research objective, not a prescribed completion rule for Q2. We make no claim of a full classification of f, a solution to every part of 404, or priority.

## Reproduction

Run from the extracted Q2 directory. The package contains source, finite data and verification logs. The Lean toolchain, external dependencies, compiled objects, duplicate releases, temporary probes and unrelated Q3 development are excluded. A few shared Lean dependencies and historical documents also discuss other parts of 404.

~~~sh
sha256sum -c SHA256SUMS
python3 Push/check_small.py
python3 Lean/first_rows.py --test 11 131 503 --depth 2
(cd Analysis/Three && python3 verify.py)
(cd Analysis/Three/Adaptive && python3 verify.py)
(cd Analysis/FiveAudit/Five && python3 verify.py)
~~~

The first script independently checks 60 finite cases across 26 primes through 101. The other checks test arithmetic and finite tables. They cannot establish an asymptotic claim by sampling. Analysis/Three/reproduce.sh regenerates the latest finite energy counts with GNU C++ and OpenMP. See local notes for further regeneration commands.

For Lean use 4.33.1 with the pinned Mathlib dependencies. The previous default root and its original checksums are preserved. Build the new endpoint explicitly.

~~~sh
cd Lean
lake exe cache get
lake build Erdos404.Q2ExactClass
lake env lean AuditBeyond.lean
lake env lean AuditUniform.lean
lake env lean AuditSmall.lean
lake env lean AuditExact.lean
for m in Q2UniformRestart Q2SmallGain Q2ExactClass
do
  lake env leanchecker -v Erdos404.$m || exit 1
done
~~~

[Earlier build and new replay logs](Lean/Verification) distinguish the prior 201-module snapshot from the three new modules. The seven new theorems were compiled against the existing dependency build using matching module sources. Each axiom audit reported only propext, Classical.choice and Quot.sound. The full project was not rebuilt from scratch for this edition. The root SHA256SUMS covers all files except itself. Component manifests are historical snapshots.

## Attribution

The collection preserves Ethan Cheung Wang's original foundation materials, acknowledgments and the earlier Project T notes. See [the earlier guide](Lean/README.md) for credits including Nathan Durfee, Jacob Branch and Cinna Davis with OpenAI Codex. The current manuscript presents deductions from those inputs and the project's formal development. It should be reviewed before citation as a theorem.
