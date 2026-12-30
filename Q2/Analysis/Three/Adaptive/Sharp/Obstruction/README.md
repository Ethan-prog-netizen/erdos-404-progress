# Erdős 404, Question 2 · An obstruction to the compact test at 3

**Result.** For the word law and pieces in Compact/README.md, the geometric mean in (C) exceeds **27.6** even with arbitrary positive real weights as in its Section 4. Hence the target 25.93 is impossible in both versions. This is a lower bound for a particular proof coefficient. It gives no lower bound for the actual sixth moment and leaves the polynomial gain open.

The proof uses the stated sizes A, B, C and the stated boundary tests. In fact it works for arbitrary lists of these sizes with the same guards. It needs no analytic estimates from the earlier notes. The enclosed Compact directory is the earlier proposal, preserved for definitions.

## 1. Normalization

In a full value class a write
$$C_a(d)=\max_u\sum_{c_i+c_j+c_k=u}(d_i d_j d_k)^{-1}.$$
The sum is over ordered triples with replacement in the class. Scale the positive weights in each nonempty class by $(C_a(d)/6)^{1/3}$ so the new maximum is 6. Write $D_a$ for their new sum, zero for empty classes. The weighted term is unchanged by scaling. The option of using the original coefficient is included by starting with all weights equal. Jensen gives
$$\Xi_d=\frac{6q^2}{N^3}\sum_a D_a^3\ \ge\ 6\left(\frac{\sum_a D_a}{N}\right)^3.$$
Also $\Xi_d\ge1$ directly from the triple repeating a least-weight word and Jensen on class sizes.

## 2. Three copies

Partition words in a full class into disjoint copies of small patterns. Within a pattern the labels are translates of a fixed list, including multiplicities, modulo q. Different copies may have different translations. For any three such copies take the coordinatewise geometric mean of their weights, denoted by $e_i$. For each fixed sum of template labels the sum of $1/(e_i e_j e_k)$ is at most 1. Indeed, assign the three indices in order to copies 1, 2, 3. The reciprocal product sum is at most 1 because the six orderings of the disjoint copies are disjoint contributions to the same full sum, whose bound is 6. Apply Hölder to this assignment and its two cyclic rotations. Furthermore $\sum e_i$ is at most the geometric mean of the three copy costs by Hölder.

For multiplicities $t=(t_1,\dots,t_l)$ at distinct labels, the following table gives lower bounds W for $\sum e_i$.

| t | W |
|---|---:|
| 1 | 1 |
| 2 | 4 |
| 1,1 | 2.88 |
| 1,2 | 6.86 |
| 2,2 | 11.53 |
| 1,1,1 | 5.45 |
| 1,1,2 | 8.65 |
| 1,2,2 | 13.73 |

Indeed let $x_j$ be the sum of reciprocals of the weights at label j. The cost is at least $\sum t_j^2/x_j$. For triple multiplicities $k=(3),(1,2),(1,1,1)$ respectively according to l, we have $p\prod x_j^{k_j}\le1$ with $p=1,3,6$ respectively. Weighted AM–GM gives a cubed cost at least $27p\prod(t_j^2/k_j)^{k_j}$. For two equal multiplicities also apply the reverse ordering to get $3(x_1x_2)^{3/2}\le1$, giving cubed cost at least $24t_1^6$. Thus **at most two copies per template** can cost less than W.

A useful fallback applies to any collection of disjoint single-label groups of sizes one or two. All but at most two groups have reciprocal sum at most 1, since three violating groups and their permutations would exceed 6. Their total cost is therefore at least the sum of squares of group sizes minus 8. For singleton groups alone the loss is at most 2.

## 3. Suffix patterns

Every 81-position piece and every isolated 27-position piece ends with nine positions starting at $x=18+81k$. Their product T has valuation 5. Group the 512 masks by suffix value modulo 243 and within each bin by suffix label c modulo 243, as defined in Compact Section 1 with D replaced by T.

For a fixed earlier prefix with product F, each bin belongs to one full value class. For two suffix sums differing by G in that bin the full label difference is
$$ (FG)'-(FG)(FT)'/(FT)=F(G'-GT'/T)\pmod q.$$
Here $q=243\cdot3^{v_3(F)}$ and fractions are interpreted 3-adically. Thus copies from different prefixes of the same bin have identical label differences. Multiplication by F embeds the suffix differences modulo 243 into residues modulo q. Deletions can leave different subpatterns. Use the original bin and the retained counts at each original label as the template key, ordering equal-label words arbitrarily.

It suffices to test k modulo 243. Translating x by a multiple of $3^9$ preserves values modulo 243. For differences divisible by 243 the derivative changes by a multiple of $3^9$, the difference itself changes by a multiple of $3^9$, and $T'/T$ has valuation at least $-3$ and changes by a multiple of $3^3$ by the reciprocal sum formula. Thus equality of labels within bins is preserved.

The exact enumeration in verify.py gives the following facts for each environment.

* There are 128 double labels and 256 singles counted within bins. All bin types and nonempty subtypes occur in the table of allowed types above.
* Total W over intact bins is at least 992.24 per 512 masks. Removing a mask reduces W by at most 5.08, including the last mask of a bin.
* Summing $W(t)-\sum t_i^2$ over every bin and every possible nonempty vector of retained counts for that bin gives at most 806.83.

Pay W on every copy meeting its bound. On all remaining copies together in one full class use the fallback on their individual label groups. At most two copies per template need this treatment, so the total shortfall per class is at most $8+2(806.83)<1622$.

## 4. Counting and averaging

Use $P=2^{27}$, $A=P-2(384\cdot2^{18}-99444000)$, $B=P-2(384\cdot2^{18}-97788000)$, $C=97788000$, $T_0=AC-P^2/64$. For an 81-position piece first impose everything except membership of the last 27 positions in the size-A list. This leaves whole sets of 512 suffixes since the incoming guard touches only the first nine bits of the last group. Let H count the words then removed. With $h=1.9379<992.24/512$ the result is
$$\sum_a D_a/N\ge h-(5.08-h)H/N-1622q/N.$$

For groups 1–3 and 4–6 the two guards lose at most $10AP^2/64$ combined by the union bound on unrestricted adjacent pairs. Hence $N\ge A(AB-10P^2/64)$, $H\le AB(P-A)$ and $q=3^{40}$. For groups 7,8,0 the last boundary is free and the first pair has at least $T_0$ choices. Thus $N\ge AT_0$, $H/N=(P-A)/A$ and $q=3^{41}$. These give $\Xi_d>38$ and $>37$ respectively.

For isolated group 0 the intact single-label groups have sum of squares $1.5P$. Each deletion costs at most 3 in this sum. The fallback gives $\sum D_a\ge1.5P-3(P-A)-8\cdot3^{13}$, giving $\Xi_d>15$. For 54 positions when $j=v_3(z+1)$ is 1 or 2, singleton fallback gives $\sum D_a/N\ge1-2\cdot3^{30}/T_0$, giving $\Xi_d>5$. Use 1 for all other included pieces.

Over $M=3^{36}$ cycles there are $2M$ first-kind pieces, $2M/3$ second-kind pieces, at least $(728/729)M/3$ isolated groups and $8M/27$ short pieces with j equal to 1 or 2. The total count is at most $10M/3$. The comparison after raising to integer powers is
$$ (38^6 37^2)^{729}15^{728}5^{648}>27.6^{7290}.$$
This proves the claim.

## 5. Reproduction and scope

Run python3 verify.py with Python 3.8 or later and assertions enabled. It enumerates suffixes, checks rational inequalities and reads both guard tables. The printed decimals are for orientation only. Both guard tables were separately regenerated and matched. To repeat that step run bash guards.sh with GNU C++ and OpenMP. The calculation takes the list sizes as specified and does not need to regenerate the much larger Flow lists. No Lean verification is claimed.

The obstruction comes from charging the largest triple sum in every value class. A different estimate could retain the dependence on the actual amplitudes inside those sums. The three-copy argument bounds the diagonal weighted majorant and does not transfer automatically to such an estimate.
