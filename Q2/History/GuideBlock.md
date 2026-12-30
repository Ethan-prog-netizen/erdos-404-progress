# Erdős 404 Q2 at 3 · Three-row second moments

Read Three.md for the written argument. This archive includes 43 project modules and supersedes the earlier focused core. The new theorem is Erdos404.Three.blockChain in P3Block.lean.

## What is proved

With $M_i$ the second moment at block boundary $i$, Lean proves
$$M_r^{1000}\le 3^{86L+12000b+27000}.$$
The theorem takes $M_0,M_r\ge0$, $M_0\le3^{10b}$, $9r\le2(L+b)$, $18\sum e_i\le r+18b$, and a representation of each pair of successive moments by a list of weighted parent cells. It derives the moment growth inequality from these inputs. It uses no assumed spectral or collision bound.

- P3Moment proves the pair-count identity used in the bound, domination of root collisions by code collisions, the finite mixture inequality, and congruence of the 216-entry list.
- P3Prices proves the lookup formula for every natural start, checks the period product, and bounds each normalized factor below by one.
- P3Block proves that a common root child implies equal truncated codes, derives the local second moment bound, controls arbitrary partial cycles, and iterates across weighted cells.

For a parent at position $y$, put $q=81\cdot3^{\min(2,v_3(y+1))}$ and $Q=q3^e$. The representation uses a finite set of passing prefix labels, a child label $f(p,i)$ for each prefix and triple, and a nonnegative cell weight. At that child the code $c_i$ must satisfy $A(p,u)+U(p,u)c_i=0\bmod q$ with $3\nmid U(p,u)$. Both coefficients can vary with the child. The scale is the density contribution per passing prefix. The weighted parent square is weight times the square of scale times prefix count, with the weight outside the square. The child contribution averages the squared densities obtained by counting assignments to each child, with multiplier scale times $Q/216$.

## Remaining connection

For Section 4 of Three.md, start after the initial short segment, so the theorem's r counts only blocks still to process. Use normalized parent volume within E for the weight and $3^\ell/6^{3h}$ for the scale at boundary h. One must still construct the representation from the actual polynomial roots, prove that the six masks enumerate the listed codes with the required multiplicities, and supply the starting bound and jump estimates. For the affine congruence take a representative of the child, evaluate the prefix equation divided by $3^\ell$ and use the residual multiplier divided by the same power. Later rows vanish at the child precision. Exceptional-set retention, the Fourier-to-density transfer and the endpoint remain outside the Lean proof at 3.

## Reproduce

Use the pinned Lean and mathlib versions. The finite kernel computations may take several minutes.

```sh
lake exe cache get
lake build Erdos404.P3Block
lake env lean AuditBlock.lean
python3 verify3.py
sha256sum -c SHA256SUMS
```
