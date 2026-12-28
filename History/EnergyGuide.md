# Erdős 404, Question 2 — split factorial blocks at 19

## Reproduction

Use Lean and Mathlib v4.33.1. The archive contains the 34-module import closure, including seven unchanged modules from cb18f099 and the earlier Band and BlockCover. The build used local dependency paths. The distributed manifest restores the project's Git dependencies. The 19 separate batches limit peak memory.

    lake exe cache get
    LEAN_NUM_THREADS=1 lake build Erdos404.JumpEnergy19
    lake env lean Audit19.lean

The included build log records the axiom checks and import audit. The optional Python 3.10+ scripts require only the standard library. Run scan19.py, jump4.py, four19.py, counts19.py and seeds19.py individually. Their outputs are included. No Python result is imported into Lean.

## Lean results

Write p = 19. For a block beginning at s, position i represents (s+i)!/s!, including 1 at position zero. Each row is 19 consecutive positions. Put the first nine on the left and the last ten on the right. A subset is a choice of positions, even when values coincide modulo a power of p.

Weighted19.single, double, triple and all_triples give the following coverage on **each side separately** for every positive m.

|Rows d|Start s|Modulus|
|---|---|---|
|1|mp − 19|p|
|2|mp² − 38|p³|
|3|mp³ − 57|p⁵|

For three rows only m modulo 361 matters. The 722 finite cases use kernel evaluation of cyclic bit masks. BlockCover.recover converts reachable bits to actual sublists. Multiplication by any natural unit modulo p is allowed. Select one sublist per residue uniformly, retaining its full integer value.

For a radix r, b representatives x separated modulo r, suffix modulus R and local power A(t) = |sum_x exp(2πitx/(Rr))/b|², summation over t = i + Rj for 0 ≤ j < r kills all off-diagonal pairs. Thus

    sum_{0 ≤ t < Rr} A(t) F(t mod R) = (r/b) sum_{0 ≤ i < R} F(i).

DenseEnergy.step proves this identity for arbitrary real F. DenseEnergy.from_support permits b to be the exact size of the subset-sum support, even when b does not divide r. DenseEnergy.total and excess iterate it. BlockEnergy provides the specialized version with r = b times an integral gap.

Weighted19.recursive uses d = min(j,3) rows at a declared endpoint jump j ≥ 1, with b = p^(2d−1) and r = p^(d−1+j). For any finite list on either side the normalized product spectrum sums over nonzero frequencies to

    19^D − 1,    D = sum max(j−3,0).

Weighted19.no_loss gives pointwise vanishing at every nonzero frequency when all jumps are at most three. These statements concern the specified selections and radices. They do not assert that every list tiles a factorial interval. For actual endpoints mp^d of valuation j, the d−1 preceding multiples of 19 have valuation one, explaining the radix.

## Four rows — exact Python computation, outside Lean

With three rows at endpoint 19^4 the two supports modulo 19^6 have sizes 44,082,429 and 47,045,871. Reassigning zero-based position 9 to the left gives 46,829,263 and 47,023,491. The corresponding energy factors are about 1.004626 and 1.000476. This illustrates why the factor 19 from the smaller selection is avoidable.

four19.py adds the preceding row and checks coverage modulo 19^7 for endpoints m·19^4 with 1 ≤ m ≤ 19. For each side, positions 19 through 75 are all divisible by p after normalization at the new start. Divide them by p and form their subset mask modulo p^6. For each first-row sum r + pk, rotate this mask by k in fibre r. Full union in each of the 19 fibres proves coverage. Output columns are m, right-side flag, number missing before translations, maximum and sum of numbers of translations tried across fibres. A failed fibre raises an exception. This is a finite range, not the full period of 19³ cases.

## A finite multiplicity bound using the computation

Every multiple of 19 modulo 19^137560 is attained by at least 2^1889570 distinct subsets of the factorials with indices 19 through 19^5−1. This deduction uses the Python checks above and below. It is not formalized in Lean.

Partition [19,19^5) backwards. At endpoint n take d = min(v₁₉(n),4) rows ending just before n, then repeat at n−19d. Every skipped internal multiple of 19 has valuation one. All endpoints divisible by 19² therefore occur. There are respectively 116222, 6498, 342 and 19 blocks of lengths one through four rows. The last endpoint 19^5 has valuation five and we discard its highest digit. The total number of digits covered is 116222 + 3·6498 + 5·342 + 7·19 = 137559. The initial 19! contributes one power of 19.

Work forward. At each start s divide the remaining target by 19^v₁₉(s!) and invert the unit part of s! modulo the block radix. Any subset matching that residue leaves the required divisibility at the next start, or the terminal target precision. Thus minimum counts multiply, regardless of carries. Choices in disjoint intervals give distinct subsets.

For one and two rows counts19.py computes the exact counts for each residue by adding a cyclic shift of the count vector for each term. The one-row minimum is 27582. For two rows the minima B_m depend only on the endpoint multiplier modulo 19, and each nonzero class occurs 361 times. For three and four rows freely choose the ten right-hand positions per row and complete using the left. This gives at least

    27582^116222 × (product_{m=1..18} B_m)^361 × 2^(30·342+40·19)

representations. Integer bit length gives the stated lower bound. For any 1 ≤ a < 19 outside {14,15,16,18}, seeds19.py supplies a positive count of choices beginning with a! below index 19 whose sum is divisible by 19. Fix one and use its negative as target. This proves the same multiplicity for divisibility by 19^137560 with prescribed first index a.

The earlier GainAtlas has a higher finite exponent for existence alone. The gain here is multiplicity and disjoint support. No infinite-depth density conclusion follows. The next obstruction is uniform control of longer blocks at arbitrarily high jumps. Repeating a fixed positive energy loss infinitely often would give a divergent product.

This builds on the supplied Erdős–Graham project and its implementation of Tao's multirow lifting approach. No priority claim is made.
