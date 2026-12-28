# Erdős 404 Question 2 — uniform four-row coverage at 19

Read Dimension19.md for the infinite-depth argument and the distinction between dimension and measure. This archive builds on the supplied project at cb18f099 and the prior GainAtlas and JumpEnergy19 work, including the implementation of Tao's multirow lifting method. No claim of priority is made.

## Verification boundary

Lean 4.33.1 and Mathlib 4.33.1 verify the reductions. The two finite propositions Fibre19.Tables and Six19.SixTable are **explicit hypotheses**. They were checked externally with exact integer arithmetic. The original fixed split is also checked externally. No external program is trusted by the Lean kernel. Dimension19.md is a paper argument. The build used local dependency paths. The archive restores the project Git manifest.

    lake exe cache get
    LEAN_NUM_THREADS=1 lake build Erdos404.Uniform19
    lake env lean AuditU.lean

Recompute the external tables on a 64-bit Linux system with GMP development libraries and OpenMP. Use one thread if memory is limited. Order of log rows may differ.

    for f in uniform standard six
    do
      g++ -O3 -fopenmp "$f.cpp" -lgmpxx -lgmp -o "$f"
    done
    OMP_NUM_THREADS=4 ./uniform > ulog
    OMP_NUM_THREADS=4 ./standard > slog
    OMP_NUM_THREADS=2 ./six > sixlog
    python3 verify19.py

## Four-row verification

Write p=19, H=p^5, Q=p^6 and T=p^7. Start at s=mp^4−76, with m positive. The terms are P_i(s)=(s+1)…(s+i), 0≤i<76. The standard split assigns offsets 0…8 in each row to the left and the rest to the right. The modified split moves index 28 (zero based) from right to left. Both splits cover every residue modulo T on each side separately.

The front row supplies a subset sum t. The remaining terms are C times the rising products starting at s+19, with C=P_19(s) congruent to 57 modulo 361. In particular c=C/p is a unit. All calculations for the reduced table take s modulo Q, hence m modulo 361. The tail mask z records its unscaled subset sums modulo Q. A cyclic rotation by the next weight followed by union records precisely the choice to take or omit it. All products before modular reduction fit in signed 64 bits, as they are bounded by T². Bit masks use GMP.

For each low digit r, write a target as r+p c X. A front sum t congruent to r requires a tail sum X−floor(t/p)/c modulo Q. Take the intersection of the 19 consecutive H-bit slices of z. A bit y in this intersection means **all** lifts of y modulo H are available. Rotate that intersection by floor(t/p)/c modulo H and take the union over t with low digit r. A full union proves coverage for every X, even as m varies by multiples of 361, since the shifts modulo H are unchanged. This proves the certificate used in Fibre19.lift. It passed in all 722 modified-split cases. The Lean proof uses 3·13 ≡ 1 modulo 19 to select the final lift. Fibre19.energy and lossless replace the prior excess by 19^(sum max(j−4,0))−1 and give exact cancellation through jump four.

For the standard split 5,904,206 low fibres remained after this sufficient test across all cases. For those fibres standard.cpp recalculates each offset modulo Q using all 19 possible starts s+jQ modulo T. It checks all 19 lifts of X by clearing the corresponding bits of need whenever a front sum works. No failures remained. Thus all 6859 multiplier classes on both sides are covered. The log columns are m, side, moved tail index (−1 for none), missing bits of the intersection, maximum shifts tried, uncovered low fibres and, for the standard version, number of failed fibre/start pairs.

## Unrestricted two-row verification

six.cpp checks all subset sums from 38 terms starting at mp^6−38 modulo p^7, m=1,…,19. No residues were missing. The cyclic update processes terms in forward order, equivalent to the reverse order in BlockCover.mask because subset sums are independent of ordering. The log records m and the missing count. Six19.classify combines this input with the previous kernel-checked tables for jumps 2 through 5. For 1≤a<19 outside {14,15,16,18}, it gives f(a,19)≥49,659,540. The four exceptions have f=0. This is a finite lower bound and does not decide whether the higher values are infinite.
