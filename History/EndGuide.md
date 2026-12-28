# Verified survival bounds at 17 and 19

Erdős 404, Question 2 · Project T

The Lean entry point is Erdos404.CylinderCover. The namespace for the ten new modules is Erdos404.Survive. This focused archive includes the full 27-module project import closure, the Lean and Mathlib pins, an audit script and the build log. The proof uses no external computation as a hypothesis.

## Results

| Prime | All precisions | Infimum over levels | Countable cylinder covers | Integer starts |
|---|---|---|---|---|
| 17 | level17 | positive17 | cover17 | integer17 |
| 19 | level19 | positive19 | cover19 | integer19 |

The first three columns of results give strict lower bounds 9/100 at 17 and 27/125 at 19. The infimum statements use a uniform larger lower bound before rounding. They do not infer strictness of an infimum from strictness at each level.

The integer results give proportions at least 9/1700 and 27/2375 respectively among starts 1 through Y for every Y ≥ 1. The target valuation is the valuation of the initial factorial plus floor(log base p of Y). Different starts can account for the bound at different Y.

## How to review

Use Lean 4.33.1 and Mathlib 4.33.1. From the extracted directory run

    lake exe cache get
    LEAN_NUM_THREADS=2 lake build Erdos404.CylinderCover
    lake env lean AuditEnd.lean

The original verification workspace used local dependency paths. The packaged manifest restores the project's Git dependencies. The log records the actual build and audit, including the final theorem types and definitions. The appended SHA-256 hashes are for the project Lean modules. The audit flags MeasureTheory and Chebyshev imports, following the existing project's conventions.

## Infinite witnesses and measure

Start p represents a p-adic integer by compatible residues. Its digit field is the entire residue modulo p^m at precision m. A surviving start admits one function from natural indices to Fin 2, selecting the terms after the mandatory initial term. At each m we read only positions 1 through p·m. All later products are divisible by p^m. The theorem simultaneous proves that this single-witness condition is equivalent to membership at every precision.

The definition outerMass is the infimum of upper bounds on the partial costs of all countable covers by residue classes. A class modulo p^d costs p^(−d). Theorem outer_eq identifies that quantity with the infimum of normalized KpMod counts. This is a direct cylinder construction. No identification theorem with a separately imported Mathlib Haar measure object is used or included. In the usual p-adic interpretation the survival set is closed and its normalized Haar measure equals this cylinder mass by continuity from above.

## Scope

These results concern the two primes and the stated gain function. They do not establish unbounded gain for a fixed positive integer or resolve all of Question 2. The accompanying proof guide explains the role of each module. The supplied project at cb18f099 provides the translation–derivative recursion and other base results. Several proofs adapt arguments from OddPrimeTailEngine, NarrowTail and Survival23. No priority claim is made.
