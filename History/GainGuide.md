# Erdős 404, Question 2. Two-row certificates at 17 and 19

This focused project builds with Lean and Mathlib v4.33.1. It contains seven unchanged project dependencies from cb18f099, the new modules and the verification log. The packaged Git manifest replaces local dependency paths. The nine batches keep the largest kernel checks in separate processes. Allow several minutes and use one Lean thread to limit memory.

    lake exe cache get
    LEAN_NUM_THREADS=1 lake build Erdos404.GainAtlas
    lake env lean AuditG.lean

## Results for ordinary integer starts

For p prime, f(a,p) is the supremum of the attainable valuations of sums of distinct factorials beginning with a!. The Lean predicate HasFactSumDiv asserts attainability of divisibility by the given prime power. These statements include the possibility of infinite f.

* FirstGaps.classify17 proves that for 1 ≤ a < 17, f(a,17) is zero for a in {12,13,14,16}, and at least 1,508,597 otherwise.
* FirstGaps.classify19 proves that for 1 ≤ a < 19, f(a,19) is zero for a in {14,15,16,18}, and at least 2,613,659 otherwise.

For positive cases the code gives a first-row seed and lifts it. For negative cases all terms with index at least p vanish modulo p. The kernel checks the remaining subsets. Thus these are exact exclusions and lower bounds, with no assertion of equality at the large values. There is no periodic extension of these lower bounds asserted for starts outside the stated ranges.

## Proof for jumps through five

For each r from 2 through 5 and each m from 1 through p, take s=m p^r−2p and q=p^(r+1). The list consists of the first 2p rising products starting at s, beginning with 1, reduced modulo q. Its subset sums attain every residue. These 144 table cases include m=p for the terminal condition. The largest q is 19^6 = 47,045,881.

BlockCover represents reachable residues by bits. Each new term rotates the bits by its residue, takes their union with the old bits and masks to q positions. The induction recover reconstructs a sublist for each set bit. Each certificate is checked with decide +kernel. The optional Python cross-check prints the count of missing residues in every case and supplies no logical assumptions.

FiveRows uses two rows at each jump. Its name refers to the maximum jump size. The existing multirow_jump_induction_with_bonus of MultiRowLifting yields divisibility at valuation v_p((p^6−2p)!)+6. The final two-row interval adds seven valuation units, so the achieved exponent is v_p((p^6)!)−1 = p^5+p^4+p^3+p²+p. This uses the project's implementation of Tao's lifting method.

## Weighted cancellation in a split block

A second result is independent of the large finite bounds. Single-row weights cannot fill holes in residue support. For a two-row block with s=m p²−2p and modulus p³, split each row after floor(p/2) entries. Join the two left pieces, and separately the two right pieces. For both primes and all 1 ≤ m ≤ p, each of these disjoint lists covers every residue modulo p³. Band.cancel selects one sublist for each target residue on either side. Giving each selected representative probability 1/p³ annihilates every additive character of frequency not divisible by p³. This does not require independent choices within a row.

Band.all_blocks extends the cancellation statement to every positive m by reducing m to its representative in 1 through p and using risingTerms_eq_of_mod_eq. The result is local to the two-row pattern. For an infinite-depth density bound the Fourier tail estimates must be made compatible with such dependent choices and larger jumps. Positive Haar measure at 17 and 19 remains open in this work. Question 3 is paused.

This work builds on the Erdős–Graham problem, the supplied project's formalization and the earlier work acknowledged there, including Lin, Tao, Kitamura, Durfee, Branch and Davis–Codex. No priority claim is made.
