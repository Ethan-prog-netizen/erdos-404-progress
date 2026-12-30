# Verified positive fractions above digit length at 3, 5 and 7

Put $L=\lfloor\log_p Y\rfloor$, and let $F_Y(k)$ count the fraction of $1\le a\le Y$ for which some sum of distinct factorials starting at $a!$ has valuation at least $v_p(a!)+k$. The following inequalities are Lean checked. The constants are small and the cutoffs large. Their purpose is to establish a uniform positive lower bound at a strictly larger multiplier.

| Prime | Required $L$ | Gain $k$ | Lower bound on $F_Y(k)$ |
|---|---:|---|---|
| 3 | at least 4,294,977,297 | $L+\lfloor L/10001\rfloor$ | $1/(8\cdot3^{2147483650})$ |
| 5 | at least 500,000 | $L+\lfloor L/301\rfloor$ | $1/(8\cdot5^{48941})$ |
| 7 | at least 500,000 | $L+\lfloor L/301\rfloor$ | $1/(8\cdot7^{41002})$ |

## Transferring estimates to a shorter sampling interval

Write $N=L-1$ and $M=k-1$. The earlier arguments produced a nonnegative random root density $r_i(w)$ at each precision $i\le M$, on a full period of length $p^M$. A positive density at $M$ supplies a witness at gain $M+1$ after the appropriate change of start. We need many such roots in the initial interval $w<p^N$. Merely counting whole periods at precision $M$ gives no lower bound here.

Let $S$ be the regular region used for the prime, closed under $w\mapsto z=w\bmod p^N$. On this region the integrated density at level $M$ is at least $p^M/2$. Write $D_J(w)=\sum_{J<i\le M}|r_i(w)-r_{i-1}(w)|$. The two variation budgets needed are
$$\sum_S D_K\le p^M/4,\qquad \sum_S D_N\le p^N/8,$$
where $K$ is the fixed cutoff in the corresponding earlier argument. The second bound is stronger because it pays for the shorter sampling length. If $r_M(z)>0$, then $r_M(w)\le D_K(w)+p^K$. Otherwise $r_N(w)=r_N(z)\le D_N(z)$ and $r_M(w)\le D_K(w)+D_N(z)$. Sum and use that each projected residue has $p^{M-N}$ preimages. The successful projections number at least $p^N/(8p^K)$.

At 3 we extend the early variation estimate from the final support to the full safe region with digit $6\bmod9$. This matters because the projected point may fail the final test. At 5 the earlier safe-region estimate already suffices. At 7 we introduce densities at intermediate precisions with the full draw length held fixed. Subtracting the Fourier inversion formulas cancels all frequencies except the primitive shell. The earlier mixed estimate then controls each absolute increment. The decay rates are $3^{-\lfloor i/5000\rfloor}$ at 3 and geometric at the other two primes. Shifting the starting point of the convergent series by a multiple of $M-N$ pays for the second variation budget.

The maps $w\mapsto3w-6,5w-9,7w-11$ are injective on the respective projected supports and give positive integers at most $Y$. Since $Y<p^{N+2}$, the stated fractions follow.

## Lean map

| Module | Main declarations under Erdos404 |
|---|---|
| Q2Strip | Strip.transfer, Strip.shifted, Strip.geo |
| Q2Strip35 | Three.wide, Three.strip, Five.strip |
| Q2SevenShell | Seven.diff7, Seven.evalD, Seven.increment |
| Q2Strip7 | Seven.periodic7, Seven.early7, Seven.strip |
| Q2Beyond | Strip.sample, Strip.beyond3, Strip.beyond5, Strip.beyond7 |

Limits.interpretation identifies the frequency with the literal factorial-sum predicate. This verification does not certify the stronger equalities and power estimates proposed in LocalDensity.md and PowerBlocks.md.
