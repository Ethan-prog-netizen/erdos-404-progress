# Erdos #404 at p = 2: the exact table, and observations

[Erdos Problem #404](https://www.erdosproblems.com/404) asks about the
behavior of

```text
f(a,p) = the largest K such that some finite increasing list
         a = a_1 < a_2 < ... < a_n
         has  p^K | a_1! + a_2! + ... + a_n!.
```

This repository presents, for the p = 2 column `f(a,2)`:

1. **The exact values of f(a,2) for every 1 ≤ a ≤ 256** (plus a handful
   of deeper rows), each certified from both sides.
2. **How an exact value is computed** — the whole pipeline, step by
   step, on the concrete case `f(2,2) = 254`.
3. **The facts that drive the search**, each shown on concrete numbers
   first.

An appendix collects **interesting observations** — records, identities,
coincidences — with the [witness gallery](witness_gallery.md) as the
at-a-glance companion.

There is also a visual GitHub Pages viewer:
[https://kitaken1.github.io/erdos-404-p2-landscape/][github-pages].
Every row opens its witness list, re-verifiable in the browser.  Data
status: 2026-07-06.

## Main contribution 1: exact values of f(a,2), 1 ≤ a ≤ 256

`f(a,2)` is exactly computed — an explicit lower witness AND a proof that
no list reaches one exponent higher — for every `1 <= a <= 256`.  A
sampled walk across the range (full table:
[data/p2_exact_table_1_256.csv](data/p2_exact_table_1_256.csv)):

| a      | 1 | 2   | 3 | 4 | 5 | 6   | 7 | 8  | 9 | 10 | 11 | 12 | 13 | 14   | 15 | 16  |
|--------|--:|----:|--:|--:|--:|----:|--:|---:|--:|---:|---:|---:|---:|-----:|---:|----:|
| f(a,2) | 0 | 254 | 1 | 6 | 3 | 133 | 4 | 13 | 7 | 14 |  8 | 13 | 10 | 1533 | 11 | 548 |

| a      | ... | 30  | 31 | 32 | 33 | 34    | 35 | 36 | ... | 62  | 63 | 64  | ... |
|--------|:---:|----:|---:|---:|---:|------:|---:|---:|:---:|----:|---:|----:|:---:|
| f(a,2) | ... | 126 | 26 | 37 | 31 | 18444 | 32 | 37 | ... | 254 | 57 | 261 | ... |

| a      | ... | 126 | 127 | 128 | ... | 150 | ... | 158 | ... | 254 | 255 | 256 |
|--------|:---:|----:|----:|----:|:---:|----:|:---:|----:|:---:|----:|----:|----:|
| f(a,2) | ... | 276 | 120 | 141 | ... | 157 | ... | 316 | ... | 895 | 247 | 459 |

Every row of the full table is clickable in the
[GitHub Pages viewer][github-pages]: the witness list opens next to the
table and can be re-verified in the browser.  A handful of deeper rows —
up to the record `f(34,2) = 18444` —
are also exactly determined; those are collected in the observations
appendix.

And you can check the Lean certificates in your browser — lean4web, no
install needed.  Three files, one per value, each sandwiching its value
from below and above:

- **[f(5,2) = 3 — open in lean4web][lean4web-5-2]**: exact, both bounds
  proved in Lean
  ([lean/S404_lean4web_5_2.lean](lean/S404_lean4web_5_2.lean)).
- **[f(4,2) = 6 — open in lean4web][lean4web-4-2]**: exact, both bounds
  proved in Lean
  ([lean/S404_lean4web_4_2.lean](lean/S404_lean4web_4_2.lean)).
- **[f(2,2) = 254 — open in lean4web][lean4web-2-2]**: exact, both
  bounds proved in Lean — the 119-term witness AND the finite search of
  contribution 2, written as a program inside the file, proved complete,
  and executed by the kernel (expect minutes, not seconds)
  ([lean/S404_lean4web_2_2.lean](lean/S404_lean4web_2_2.lean)).

Each file runs its `#print axioms` audit live in the editor (lower
bounds: no axioms at all; exact-value packagings: at most `propext`).

[lean4web-5-2]: https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2FKitaKen1%2Ferdos-404-p2-landscape%2Fmain%2Flean%2FS404_lean4web_5_2.lean
[lean4web-4-2]: https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2FKitaKen1%2Ferdos-404-p2-landscape%2Fmain%2Flean%2FS404_lean4web_4_2.lean
[lean4web-2-2]: https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2FKitaKen1%2Ferdos-404-p2-landscape%2Fmain%2Flean%2FS404_lean4web_2_2.lean
[github-pages]: https://kitaken1.github.io/erdos-404-p2-landscape/


## Main contribution 2: how an exact value is computed

Every exact value is a PAIR of independent finite facts: an explicit
witness list (lower bound) and an exhaustive no-witness decision (upper
bound).  Here is the whole pipeline on one concrete value:
`f(2,2) = 254`.

### Step 1 — grow a witness: f(2,2) >= 254

Start from `[2]` and keep appending terms whose factorials cancel the
lowest surviving power of 2 in the running sum:

```text
[2]           2!            = 2   = 2^1        =>  f(2,2) >= 1
[2, 3]        2! + 3!       = 8   = 2^3        =>  f(2,2) >= 3
[2, 3, 5]     2! + 3! + 5!  = 128 = 2^7        =>  f(2,2) >= 7
    ...
[2, 3, 5, 6, 7, 11, ..., 254]                  =>  f(2,2) >= 254
              119 terms; the sum is divisible by 2^254
```

Each line is a complete certificate on its own: checking it is modular
arithmetic straight from the definition, nothing more —
`scripts/verify_witness_file.py` does exactly this check for the shipped
record witnesses (0.2 s even for the 9216-term a = 34 list).  The final
119-term list is proved in Lean ([lean/S404_2_2_254.lean](lean/S404_2_2_254.lean)).
(For the deepest rows the list is instead reconstructed backward from a
passing DP run — same certificate, same dumb check.)

At 254 the growth stalls: no extension the search finds cancels level
255.  That is a suspicion, not a proof.  Step 2 turns it into one.

### Step 2 — prove no list does better: f(2,2) <= 254

`f(2,2) >= 255` quantifies over ALL finite lists — but modulo `2^255`
almost every factorial is invisible.  Write `v_2(m)` for the number of
factors of 2 in `m` (so `v_2(120) = 3`, because `120 = 2^3 * 15`).  For
factorials, count the factors of 2 directly: among `1, 2, ..., n` every
2nd integer contributes one factor, every 4th a second, every 8th a
third, and so on (Legendre's formula).  At `n = 256`:

```text
v_2(256!) = floor(256/2) + floor(256/4) + floor(256/8) + ... + floor(256/256)
          = 128 + 64 + 32 + 16 + 8 + 4 + 2 + 1
          = 255.
```

Every term of that sum only grows with `n`, so `v_2(n!) >= 255` for
every `n >= 256`.  Hence:

```text
n! == 0 (mod 2^255)  for every n >= 256
=>  besides the forced head 2, only the 253 candidates 3, 4, ..., 255
    can matter mod 2^255.
```

A dynamic program walks those candidates level by level and records
EVERY residue mod `2^255` a valid list could reach.  The residue 0 is
never reached — no witness exists:

```bash
python3 scripts/p2_exact_search.py one --a 2 --p 2 --target 255
#  -> Result: no witness                =>  f(2,2) <= 254
```

A finite search whose "no" answer is a theorem.

### Step 3 — put the two sides together

```text
f(2,2) >= 254     Step 1: explicit witness, proved in Lean
f(2,2) <= 254     Step 2: exhaustive decision — no witness at 255
---------------------------------------------------------------
f(2,2)  = 254     exactly
```

— independently re-deriving Lin's upper bound recorded on the problem
page.  House rule for every deep row: both boundary decisions are re-run
in a second, independently written implementation.

The same three steps settle every row of the table.  More worked
examples — from the six-line hand proof of `f(5,2) = 3` to the a = 34
record — are in
[determining_exact_values.md](determining_exact_values.md).

## Main contribution 3: the facts that drive the search

### Odd a: the value is frozen — f(a,2) = v_2(a!)

Take `a = 5`.  Then `5! = 120 = 2^3 * 15`, while `6! = 720 = 2^4 * 45` —
and every later factorial carries even more factors of 2.  The tail can
never repair the deficit at `2^3`; watch it stay pinned:

```text
5!            = 120  = 2^3 * 15
5! + 6!       = 840  = 2^3 * 105
5! + 6! + 7!  = 5880 = 2^3 * 735        ... always 2^3 * odd.
```

So the one-term list `[5]` is already optimal: `f(5,2) = 3`.  Nothing
about 5 mattered except parity — for odd `a` the next integer `a+1` is
even, so every later factorial is strictly deeper in 2s than `a!`, and

```text
f(a,2) = v_2(a!)          for every odd a.
```

No search needed.  Formalized end-to-end in `lean/S404_5_2_exact.lean`.

### Even a: cancellation opens the game

Take `a = 4`.  Now `5! = 5 * 4!` and 5 is odd, so `4! = 24 = 2^3 * 3`
and `5! = 120 = 2^3 * 15` sit at the SAME power of 2 — and terms at the
same level can cancel each other deeper:

```text
4! + 5!       = 144  = 2^4 * 9          one level gained already
4! + 5! + 7!  = 5184 = 2^6 * 81         =>  f(4,2) >= 6   (in fact exact)
```

The second line is an instance of an identity that works at every `a`:

```text
a! + (a+1)! + (a+3)! = a! * (a+2)^3        (at a = 4:   24 * 6^3 = 5184)
```

This is why even rows run far above `v_2(a!)` — e.g. `v_2(6!) = 4` but
`f(6,2) = 133`.  All the depth of the problem lives at even `a`.

### Three structural facts organize the search

```text
normalize:    measure depth beyond the head:  g(a,2) = f(a,2) - v_2(a!).
              The cube identity above gives g >= 3 for every even a.

determinacy:  whether g(a,2) >= G depends only on a mod 2^G.  Every
              computed row is therefore a residue-class theorem.

decidability: each level is one finite decision (Step 2 above), so
              f(a,2) is exactly computable WHEREVER it is finite.
```

Determinacy in action: `g = 3` happens exactly on `a == 4 (mod 8)`, and
the table shows it —

```text
a:            4     12     20     28
v_2(a!):      3     10     18     25
f(a,2):       6     13     21     28        = v_2(a!) + 3, every time.
```

What remains open is exactly one statement — the open core of #404 at
`p = 2`: **is `f(a,2)` finite for EVERY even `a`?**  The measured
survival density decays like `~ 11.5/G`, and every tracked spike except
the champion 594 (observations appendix) has died — but a hypothetical infinite
survivor could never be certified by computation of this kind: witnesses
only ever prove lower bounds.

## Files

```text
forpublication4p2v2/
├── README.md                            this file
├── index.html                           source for the GitHub Pages viewer
├── determining_exact_values.md          the method, by worked example
├── witness_gallery.md                   the interesting witnesses, at a glance
├── lean/
│   ├── README.md                        what each file proves; axiom audit
│   ├── S404_5_2_exact.lean              f(5,2) = 3, two-sided
│   ├── S404_4_2_exact.lean              f(4,2) = 6, two-sided
│   ├── S404_2_2_254.lean                f(2,2) >= 254, lower bound
│   ├── S404_lean4web_5_2.lean           f(5,2) = 3 for the browser (lean4web)
│   ├── S404_lean4web_4_2.lean           f(4,2) = 6 for the browser (lean4web)
│   └── S404_lean4web_2_2.lean           f(2,2) = 254 for the browser (lean4web)
├── scripts/
│   ├── verify_witness_file.py           definition-level witness checker
│   ├── p2_exact_search.py               exact finite decisions, ordinary rows
│   ├── p2_scaled_gate_search.py         scaled gate DP for deep rows (a = 34)
│   ├── p2_scaled_witness.py             witness reconstruction from a DP run
│   └── build_viewer.py                  regenerates the data inside index.html
└── data/
    ├── p2_exact_table_1_256.csv         exact f(a,2) for 1 <= a <= 256
    ├── a34_g18412_witness_indices.txt   9215 indices: f(34,2) >= 18444
    ├── a1102_g11536_witness_indices.txt 5730 indices: f(1102,2) >= 12633
    ├── a3456_g4823_witness_indices.txt  2391 indices: f(3456,2) >= 8275
    └── *_witness_metadata.json          provenance for each witness file
```

The witness file for `a` lists the indices `n > a` whose factorials join
`a!`; it certifies `g(a,2) >= G` in normalized form, i.e.
`f(a,2) >= G + v_2(a!)`.

## Reproduce

Definition-level verification of the three big witnesses (seconds):

```bash
python3 scripts/verify_witness_file.py --a 34   --g 18412 --file data/a34_g18412_witness_indices.txt
python3 scripts/verify_witness_file.py --a 1102 --g 11536 --file data/a1102_g11536_witness_indices.txt
python3 scripts/verify_witness_file.py --a 3456 --g 4823  --file data/a3456_g4823_witness_indices.txt
```

The two-sided boundary of the biggest spike (seconds each):

```bash
python3 scripts/p2_scaled_gate_search.py one --a 34 --extra-target 18412 --max-states 100000   # witness exists
python3 scripts/p2_scaled_gate_search.py one --a 34 --extra-target 18413 --max-states 100000   # no witness
```

(`extra-target` counts beyond `v_2(34!) = 32`, so these are the decisions
`f(34,2) >= 18444` and `f(34,2) >= 18445`.)

An ordinary exact row, upper decision for `f(2,2)`:

```bash
python3 scripts/p2_exact_search.py one --a 2 --p 2 --target 255      # -> no witness, so f(2,2) <= 254
python3 scripts/p2_exact_search.py exact --a 4 --p 2 --limit 20 --witness   # -> f(4,2) = 6, witness [4,5,7]
```

The Lean certificates (needs any recent Lean 4; last checked with 4.31.0):

```bash
lean lean/S404_5_2_exact.lean
lean lean/S404_4_2_exact.lean
lean lean/S404_2_2_254.lean
lean lean/S404_lean4web_2_2.lean    # f(2,2) = 254 EXACT: the kernel replays the search (~6 min)
```

## AI usage

The Lean formalizations, the search programs, and the write-ups in this
repository were prepared with assistance from Codex 5.5 (xhigh
reasoning), ChatGPT 5.5 Pro, and Claude Code (Fable 5).

## References

- Erdos Problem #404, problem page:
  <https://www.erdosproblems.com/404>
  (statement source: <https://www.erdosproblems.com/latex/404>).
- Lin's upper bound `f(2,2) <= 254`, recorded on the Erdos Problems pages
  for [#404](https://www.erdosproblems.com/latex/404) and
  [#403](https://www.erdosproblems.com/latex/403); the finite search here
  re-derives it independently.
- P. Erdos and R. L. Graham, *Old and new problems and results in
  combinatorial number theory*, Monographies de L'Enseignement
  Mathematique 28 (1980) — the problem's original source, as cited by the
  problem page.

## Appendix: interesting observations

### The records

The largest exact values known, each certified by the two-sided pipeline
of contribution 2:

| a    | f(a,2) | lower witness                        |
|-----:|-------:|--------------------------------------|
|   34 |  18444 | 9216-term list — ships in `data/`    |
| 8190 |  16396 | `8190 = 2^13 - 2`, shadow family     |
| 1102 |  12633 | 5731-term list — ships in `data/`    |
| 3456 |   8275 | 2392-term list — ships in `data/`    |
|   14 |   1533 | `14 = 2^4 - 2`, shadow family        |
|    2 |    254 | 119-term list — proved in Lean       |

Beyond all of these sits one certified lower bound whose exact value is
still being hunted:

```text
f(594,2) >= 66126        the current champion; no death found yet
```

### A power of two, on the nose

```text
2! + 3! + 5! = 2 + 6 + 120 = 128 = 2^7
```

The smallest interesting witness in the whole p = 2 column: its sum is
not just divisible by a high power of two — it IS one.

### Violent non-monotonicity

| a      | 32 | 34    | 36 | 38  | 40 |
|--------|---:|------:|---:|----:|---:|
| f(a,2) | 37 | 18444 | 37 | 828 | 45 |

The record does not sit on a hill.  It is a needle.

### Forbidden depths

The normalized depth `g(a,2) = f(a,2) - v_2(a!)` NEVER takes the values
1, 2, 4, 5 — and it takes the value 3 exactly on `a == 4 (mod 8)`.  Up
to depth 24 the attained set is exactly `{3} ∪ [6, 24]`.

### One witness shape serving infinitely many integers

```text
a == 150 (mod 512):     [a, a+1, a+2, a+4, a+5, a+6, a+7, a+9]
```

One 8-term pattern, shifted along an arithmetic progression, certifies
`g = 11` for every member of the class at once: `f(150,2) = 157`,
`f(662,2) = v_2(662!) + 11`, `f(1174,2) = v_2(1174!) + 11`, ... forever.

### The shadow family a = 2^t - 2

Here the cube identity guarantees depth `g >= 3t` — and the actual
values ignore the guarantee and follow no visible pattern:

| t           | 2   | 3   | 4    | 5   | 6   | 7   | 8   | 9    | 10   | 11   | 12   | 13    |
|-------------|----:|----:|-----:|----:|----:|----:|----:|-----:|-----:|-----:|-----:|------:|
| a = 2^t - 2 | 2   | 6   | 14   | 30  | 62  | 126 | 254 | 510  | 1022 | 2046 | 4094 | 8190  |
| f(a,2)      | 254 | 133 | 1533 | 126 | 254 | 276 | 895 | 1019 | 1195 | 2603 | 4443 | 16396 |

Two curiosities inside this one table: `f(62,2) = 254 = f(2,2)` — a pure
numerical coincidence (the two rows die at different normalized
depths) — and the `t = 13` member exploding to 16396, the second-largest
exact value known.

### Exact values no search could ever touch

Exactness is contagious upward: `g` is constant on the residue class
`a mod 2^g(a)`, so each finite row pins infinitely many integers.

```text
from f(2,2)  = 254:    every a == 2 (mod 2^253) has g(a,2) = 253
                       — exact rows at 77-digit integers;
from f(34,2) = 18444:  every a == 34 (mod 2^18412) has g(a,2) = 18412
                       — exact rows at 5543-digit integers.
```

All of the objects behind this appendix are laid out to be LOOKED AT in
the witness gallery, [witness_gallery.md](witness_gallery.md): the full
119-term list for `f(2,2)`, the anatomy of the a = 34 record, the shadow
table — at-a-glance lists and tables, every number machine-verified.
The raw witness files live in `data/`, and the
[GitHub Pages viewer][github-pages] makes every row clickable with
in-browser re-verification.

## Appendix: the Lean certificates

Three self-contained certificate files, plus a browser edition of each
(core Lean 4, no imports, no mathlib, no `native_decide`; see
`lean/README.md` for the axiom audit):

```text
lean/S404_5_2_exact.lean    f(5,2) = 3    EXACT: both bounds proved in Lean
lean/S404_4_2_exact.lean    f(4,2) = 6    EXACT: both bounds proved in Lean
lean/S404_2_2_254.lean      f(2,2) >= 254 lower bound: the witness alone
lean/S404_lean4web_*.lean   browser editions, one file per value, for
                            lean4web (links in contribution 1).  The 2_2
                            edition is the strongest file of the package:
                            f(2,2) = 254 EXACT, both bounds in Lean — the
                            finite search of contribution 2 is written as
                            a program inside the file, proved complete
                            (walk_complete), and executed by the kernel
                            (walk_empty).  It agrees with Lin's
                            f(2,2) <= 254 cited on the Erdos Problems
                            page — but no longer needs it.
```

`S404_5_2_exact.lean`, `S404_4_2_exact.lean`, and the browser edition
`S404_lean4web_2_2.lean` are, to our knowledge, the first fully two-sided
formal determinations of values of f: not just "this list works" but "and
no list can do better", as one theorem — at `f(2,2) = 254` with the
deciding search itself performed inside the proof checker.

### Target theorem: natural language vs Lean formalization

The final statement of
[lean/S404_lean4web_2_2.lean](lean/S404_lean4web_2_2.lean), in both
languages, so the formalization itself can be checked by eye.

**In words.**

```text
Definition.  f(2,2) >= K  means:  some finite increasing list of
             integers starting at 2,    2 = a_1 < a_2 < ... < a_n,
             has    2^K | a_1! + a_2! + ... + a_n!.

Theorem.     f(2,2) >= 254 holds, and every attained exponent is
             at most 254.   In one phrase:  f(2,2) = 254.
```

**In Lean** — self-contained: the definition of `f` is embedded in the
statement, so nothing outside this display needs to be trusted except
`fact` and `List`:

```lean
theorem f_2_2_eq_254_expanded :
    let f : Nat -> Nat -> Nat -> Prop :=
      fun a p k =>
        ∃ T : List Nat,
          T.head? = some a ∧
          T.Pairwise (fun x y => x < y) ∧
          (p ^ k) ∣ (T.map fact).sum;
    f 2 2 254 ∧ ∀ k, f 2 2 k → k ≤ 254 := by
  exact ⟨f_2_2_ge_254_as_f_statement, f_2_2_le_254⟩
```

Everything before `:= by` is the CLAIM: first the definition of `f`,
then the two-part statement `f 2 2 254 ∧ ∀ k, f 2 2 k → k ≤ 254`.
Everything after `:= by` is the proof — it simply pairs the lower-bound
theorem (the 119-term witness) with the upper-bound theorem (the
search), both proved earlier in the same file.

**The dictionary** — row by row, why the Lean statement says the English
sentence:

| natural language                             | Lean fragment                     |
|----------------------------------------------|-----------------------------------|
| a finite list of integers                    | `T : List Nat`                    |
| the list starts at `a`                       | `T.head? = some a`                |
| strictly increasing: `a_1 < a_2 < ... < a_n` | `T.Pairwise (fun x y => x < y)`   |
| the sum of factorials `a_1! + ... + a_n!`    | `(T.map fact).sum`                |
| `n!` itself                                  | `fact`, defined in the same file: `fact 0 = 1`, `fact (n+1) = (n+1) * fact n` |
| `p^K` divides that sum                       | `(p ^ k) ∣ (T.map fact).sum`      |
| some list achieves exponent `K` — `f(a,p) >= K` | `∃ T : List Nat, ...`          |
| exponent 254 is attained                     | `f 2 2 254` — first conjunct      |
| no exponent above 254 is attained            | `∀ k, f 2 2 k → k ≤ 254` — second conjunct |
| `f(2,2) = 254`, the largest attained exponent | the conjunction — "attained" + "bound" = "maximum", no max operator needed |

**The audit.**  The last lines of the file ask Lean itself:

```lean
#check @f_2_2_eq_254_expanded  -- prints the statement exactly as claimed
#print axioms f_2_2_eq_254     -- prints:  [propext]
```

No `sorry` anywhere — a `sorry` would appear in that output as the axiom
`sorryAx`, and it does not.  No `native_decide` — that would appear as
`Lean.ofReduceBool` (trusting the compiler); the search is run by the
KERNEL.  No `Classical.choice`.  The lower-bound theorems and the search
run itself (`walk_empty`) report **no axioms at all**; the exact-value
theorems report only **`propext`**, one of the three axioms built into
Lean's kernel, entering through core arithmetic lemmas.  The same
packaging, dictionary, and audit apply verbatim to `f(5,2) = 3` and
`f(4,2) = 6` in their files.
