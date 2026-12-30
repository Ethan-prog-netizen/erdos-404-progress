# Erdős 404 · Question 2 · Gains above the digit length

Project T • 29 December 2026

For a positive starting index $a$, include $a!$ and any finite selection of later distinct factorials. The gain is the valuation of the sum above $v_p(a!)$. Write $F_Y(k)$ for the fraction of starts through $Y$ admitting gain at least $k$, $L=\lfloor\log_pY\rfloor$, and $\beta_p$ for the infimum of the Haar fractions passing each finite precision. The question here concerns varying starts.

## Results and evidence

1. **Lean checked.** VerifiedBeyond.md gives explicit uniform positive lower bounds for $F_Y(L+\lfloor L/d\rfloor)$ for all sufficiently large $Y$. Here $d=10001$ at 3 and $d=301$ at 5 and 7. The five new modules prove the projection estimate, the prime-specific variation estimates and the sampling theorems.
2. **Written proof for review.** LocalDensity.md gives an argument for convergence to $\beta_p$ at those thresholds for 3 and 5. It also handles initialization at 7 for the next result.
3. **Written proof for review.** PowerBlocks.md gives an argument for $F_Y(\lfloor Y^{\eta_p}\rfloor)\to\beta_p$ at each fixed prime $p\ge7$, with $\eta_p=1/(1000(2^{20}\lceil\log_2p\rceil^2)^2)$. This would include every fixed positive multiple of $L$ by monotonicity and the upper bound Limits.optimal. The proof uses a prescribed next target and a truncated Fourier estimate. Read Section 1 before LocalDensity.md.
4. **Written proof for review.** TypicalPrimes.md bounds $p(1-\beta_p)$ between $\log_2 p-O(\log\log p)$ and $O((\log p)^2(\log\log p)^2)$ outside a set of primes of relative density zero.

The previous Lean results include the exact limiting fraction for every positive integer multiplier at primes 11 through 127 and when $\log p\ge10^{20}$, and a diverging multiplier without a specified speed on those ranges. At 2 the limiting fraction is zero for every divergent threshold. Distribution.md, AllPrimes.md, Restart.md, Exceptions.md and Notes document the earlier stages. Their lists of open issues reflect those stages.

## What remains

The written proofs need independent review and formalization. In particular there is a gap in uniform Lean coverage for primes above 127 with natural logarithm below $10^{20}$. Arbitrary fixed multipliers at 3 and 5, optimal growth rates and a leading asymptotic for the exceptional fraction in elementary functions remain unresolved here. Positive absolute bounds alone do not imply convergence to the full limiting fraction.

## Reproduction

The archive includes 201 project dependency modules, the root import, the audit and the pinned package configuration. The original build used Lean 4.33.1 with local dependencies at the pinned revisions. The distributed manifest uses Git locations. External packages and compiled objects are omitted. From the extracted root run

~~~sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build Erdos404.Q2Beyond
lake env lean AuditBeyond.lean
for m in Q2Strip Q2Strip35 Q2SevenShell Q2Strip7 Q2Beyond
do
  LEAN_NUM_THREADS=1 lake env leanchecker -v Erdos404.$m || exit 1
done
python3 first_rows.py --test 11 131 503 --depth 2
~~~

Verification/build.txt contains the build and theorem audit. Verification/replay.txt includes the kernel replays. The arithmetic examples in row_checks.txt are separate from the proofs.

## Attribution

This project builds on work by Nathan Durfee, Jacob Branch and Cinna Davis with OpenAI Codex. See also the [earlier Branch announcement](https://github.com/AstroCat93/erdos-404-research/issues/3) concerning odd primes. No priority claim is made. The scope is Question 2. Nothing in this package establishes infinite gain for a prescribed positive integer.
