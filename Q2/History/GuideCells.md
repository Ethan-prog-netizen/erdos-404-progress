# Erdős 404 Q2 at 3 · From factorial roots to second moments

This cumulative archive contains 48 project modules. Three.md gives the written argument. The current Lean endpoint for Section 4 is Erdos404.Three.fullMoment in P3Cells.lean.

## What changed

The old blockChain theorem required a list of weighted cells representing successive moments. The new proof constructs those lists for the actual factorial polynomials. It also proves independence from the number of later rows at the precision under consideration.

For $m$ rows define $\rho(m,L,a)=3^L6^{-m}$ times the number of draws for which $3^L$ divides $H_S(a)$ from Section 1 of Three.md. For $z<3^b$ and $L\ge b$ define

$$M(z,b,m,L)=3^{-(L-b)}\sum_{j=0}^{3^{L-b}-1}\rho(m,L,z+3^b j)^2.$$

Write $s$ for the number of rows already used at the initial boundary, $r$ for the number of three-row steps after that boundary, $R$ for any number of subsequent rows and $L=l(r)$. Then fullMoment proves

$$M(z,b,s+3r+R,L)^{1000}\le 3^{86L+12000b+27000}.$$

In particular the exponential coefficient is 0.086. This coefficient measures the growth of a mean square.

## Exact assumptions of fullMoment

- $z<3^b$, $b\ge6$, $z\equiv6\bmod9$, $z+s\equiv3y\bmod3^6$.
- The jumps through row $s+3r$ at $z$ are at most $b$.
- At every boundary $0\le i\le r$, $l(i)=2+V_{s+3i}(z)\ge b$, with $l(0)\le5b$.
- For $i<r$, $l(i+1)-l(i)=4+\mathrm{band}((y+i)\bmod81)+e_i$. The band is 2 for residue 8 modulo 9, 1 for other residues equal to 2 modulo 3, and 0 otherwise.
- $9r\le2(L+b)$ and $18\sum_{i<r}e_i\le r+18b$.

The next arithmetic task is to supply these data at the chosen cut. In the written proof one takes $y=(z+s)/3$ and $e_i=\max(0,v_3(y+i+1)-2)$. The remaining steps also include controlling discarded roots, connecting the primitive energy estimate to the density increments, summation, and transfer to integer starts. This package does not prove positive survival at 3 end to end.

## Five new modules

| File | Main proof |
|---|---|
| P3Draw.lean | Turns binary factorial index sets into row sums and factors an appended draw. |
| P3Enum.lean | Constructs a bijection from table positions to three-row draws and identifies their values. |
| P3Child.lean | Finds the unique child root for each passing extension and derives the affine congruence with unit coefficient. |
| P3Realize.lean | Constructs the parent data, proves the child counts, and identifies the weighted density squares. |
| P3Cells.lean | Partitions a residue class, supplies the list for blockChain, bounds the initial moment, and extends to any later horizon. |

The local theorem density_step has no assumed collision bound. The theorem represent supplies both moment identities from the same list of cells. The final theorem uses the earlier exact cycle computation via factorialMoment and blockChain.
## Reproduce

Use the pinned Lean and mathlib versions. The finite kernel computations may take several minutes.

```sh
lake exe cache get
lake build Erdos404.P3Cells
lake env lean AuditCells.lean
python3 verify3.py
sha256sum -c SHA256SUMS
```
