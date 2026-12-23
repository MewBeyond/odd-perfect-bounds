# Audit of Heights and repeated prime divisors of odd perfect numbers

**Recommended repository** `MewBeyond/odd-perfect-bounds`

[Paper](paper/main.pdf) · [Source](paper/main.tex) · [Mathematical guide](paper/README.md) · [Formal statements](lean/Conventions.lean) · [Lean rebuild](lean/README.md)

GPT-6.3 Astra and Gemini 4 Neon · December 2026

AI-collaborative preprint. Not peer reviewed.

## Logical scope

Theorem 1 is unconditional. Theorem 2 and part B of Theorem 3
assume only B. Part V of Theorem 3 and Theorem 4 assume only V.
Each conditional application uses just the input indicated.
We prove neither nonexistence nor unrestricted finiteness of
odd perfect numbers.

Both inputs refer to openai/math at commit
25d68c071b4859f800ddbe07a3d51f37830104d2.
B is the following case of Theorem A, lines 120 to 137 of
preprints/The-abc-conjecture-December-11-2026/build/main.tex,
blob c6e8f56d4b1fc5666b332365ca69c2824d4130ac.
For coprime positive integers a and b with sum c, the number c
is at most the larger of K and the radical of abc raised to one
plus one billionth. Start with the product of 1000000000000000 and
1000000001. Six iterations of raising two to the current value give K.

V is the following case of Theorem A, lines 223 to 287 of
preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex,
blob 4db3eaad8ae5815550a79cc4557238422d28d919.
Use a product of a fixed positive number of projective lines over
the rationals,
with the reduced coordinate marks zero, one and infinity, the standard
integral model, only the infinite place excluded, degree bound one
and Segre heights for both bundles. For each such dimension and each
positive rational tolerance there are a nonzero rational polynomial
and a positive integer constant. For every tuple of integers at least
two off its zero set, multiply the sum of their natural logarithms by
one minus the tolerance. The result is at most the constant plus
the sum of log p over distinct primes p dividing any coordinate
or its predecessor.

## Reading the two inputs

The statements [B, Theorem A](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L120-L137) and
[V, Theorem A](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L223-L287) are pinned hypotheses. The Git blob IDs above
were recomputed from the full source bytes. The displayed line ranges
include the conventions used in taking the specializations.
[Conventions.lean](lean/Conventions.lean) gives two equivalences,
`OPN.Article.read_B` and `OPN.Article.read_V`, expanding the input
propositions to arithmetic inequalities.

* [BInput](lean/Odd/BInput.lean) uses $`\varepsilon=10^{-9}`$ and
  $`1+\lceil1/\varepsilon\rceil=1000000001`$. The cutoff
  $`K`$ is an explicit real iterate. The size estimates are effective
  under B but impractical as numerical search limits.
* [VInput](lean/Odd/VInput.lean) uses degree one, with discriminant
  term zero. On $`(\mathbb P^1)^j`$ the marked log canonical bundle is
  $`\mathcal O(1,\ldots,1)`$. Both heights for the chosen presentations
  equal $`\sum_i\log z_i`$. At a prime meeting multiple marks the
  contribution is still $`\log p`$. With $`P`$ nonzero and
  $`P(z_1,\ldots,z_j)\ne0`$, the input is

```math
(1-\eta)\sum_{i=1}^j\log z_i
\le C+\log\mathrm{rad}\left(\prod_{i=1}^j z_i(z_i-1)\right).
```

The prime sets used in counting can vary after the choice of
$`P,C`$. Those choices may change with the dimension $`j`$ or rational
tolerance $`\eta`$. Section 1.6 gives the geometric specialization.
The Lean development starts at its arithmetic conclusion. It proves
the treatment of the polynomial zero set, including the path case
where the points need not fill a grid. It does not certify either
external manuscript or the geometric specialization.

## Points to check in the proofs

In the table, names in `Article` are relative to `OPN.Article`.
The cross-references in Section 14 lead to individual intermediate
results.

| Result | Input | Verification entry points |
| --- | --- | --- |
| Any subset of rows in a formal product, including repeated or composite bases | None | `one` and [the cut argument](lean/Odd/Profile.lean) |
| Uniform base $`2.999`$ for $`\log N`$ in the number of distinct prime factors | B | `two` and [the last height step](lean/Odd/Growth.lean) |
| Distinct powers with a small residual including multiplicities | B | `three_B`, `prime_pairs_B` |
| Truncated joint count with two moving sets | V | `three_V`, `prime_pairs_V` |
| All components, including the Euler component | B and V as separate implications | `all_indices_B`, `uniform_index`, `all_indices_V`, `uniform_radical` |
| Path contraction for a bounded group of square classes | None | `class_block`, `slow_rows` and [the class argument](lean/Odd/Contraction.lean) |
| An absolute limit on slow paths with no group restriction | V | [`OPN.Chain.finite_slope`](lean/Odd/LengthLimit.lean) |
| Identification of repeated primes by the quotient of product and least common multiple | None | `quotient_eq`, `two_suppliers` |
| Uniform count, deletion estimates and consequences | V | `four`, `four_general`, `four_finite`, `four_mass`, `four_diffuse` |

Three distinctions matter for interpreting the claims.

1. The weighted deletion estimate covers formal products. The proof
   with base $`2.999`$ uses genuine prime factorizations. Its argument
   excludes six consecutive regular steps and accumulates the loss
   from all other steps. It does not rule out an isolated pair of
   near-maximal steps.
2. Composite bases can represent the same power. Part B of Theorem 3
   counts distinct powers. The pair counts use prime bases, and the
   finite-set proofs establish finiteness as well as the cardinal
   bound. The application to the component index requires no
   polynomial nonvanishing condition. It does not assert that the
   five families of evaluations in the [bounded-index statement](https://github.com/p-gourseaud/odd_perfect_abc_finiteness/blob/1326ac5f17fa014c4d98b35ac057f8d706191d97/Challenge.lean#L142-L182)
   are nonzero.
3. In Theorem 4, $`t`$ counts primes dividing at least two different
   divisor sums. The estimate $`k\le C_b b^t`$ for every fixed
   $`b>1`$, where $`k=\omega(N)`$, gives a conditional answer to the
   question on page 21 of [Xin](https://doi.org/10.5281/zenodo.25191348).
   There is no bound here on $`C_b`$ as $`b`$ decreases to one.
   When $`t`$ is comparable to $`k`$, this estimate cannot bound $`k`$.

The literature comparisons in Section 2 concern the cited versions.
They are separate from the mathematical dependencies. Searches of
public indexes cannot establish priority against every manuscript.

## Reproducibility

The supplied [Lean script](lean/verify.ps1) and the rebuild commands
in the two guides are the public verification route. The additional
tests below describe checks performed on this edition.

### Formal checks

The test environment used Lean 4.24.0, Mathlib v4.24.0 and the matching
package dependencies. From checked sources, 1,905 Mathlib modules were
compiled in isolation. The exact closure used by the proofs had 21
direct Mathlib imports and 1,877 Mathlib modules in total. It also
resolved 248 modules from seven dependency packages and 1,600 from
the Lean distribution. No previously built project object was
available on the library search path.

Three Mathlib objects built from source differed bytewise from
those in the development cache. The verification path used the
source builds throughout. Rebuilding those three modules again
against the isolated closure reproduced all three source-build
hashes.

Each independent run began in an empty build directory and used
`--trust=0 -DwarningAsError=true`. Windows PowerShell 5.1.26100.10068
and PowerShell 7.7.0 ran the commands in [the Lean guide](lean/README.md)
with four concurrent compilers. Both used the normal verification mode
without `-Refresh`. The complete log and the source inventory matched
the reference bytes in each run.

* All 113 proof modules, including `Conventions`, compiled without
  diagnostics. [Check.lean](lean/Check.lean) reports 224 other named
  declarations and 711 named proofs. Of the 711 foundation reports,
  701 list all three standard principles and the others use subsets.
* [Kernel.lean](lean/Kernel.lean) starts again from the external
  libraries and replays 1,552 distinct declarations. The 1,214
  theorem entries include two exact repeats, compared by type,
  universe parameters and proof term. The union of logical
  dependencies is `propext`, `Classical.choice` and `Quot.sound`.
* The checker enforces a profile for every named proof, examining
  both its type and the transitive project declarations. There are
  574 without B or V, 94 with B alone and 43 with V alone. This
  includes the two equivalences explaining the inputs. The
  conditional propositions are ordinary arguments. Neither is
  installed as a global principle.
* The 113 project objects matched byte for byte across the three
  clean builds. A separate client compiled 31 statement checks.
  An independent walk of compiled bodies checked 84 selected paths from 22 results
  to the steps they use. In particular, `class_block` reaches the
  square-root separation proof and `four` reaches both the class
  argument and the joint count. Five deliberately wrong input
  assignments were rejected on detached copies.
* Both PowerShell versions rejected one-byte changes to a source,
  the log and the file inventory in separate trials. They also
  rejected an extra source file and two contaminated library paths.
  No controls are part of the proof.

### Typesetting and documentation

The [paper guide](paper/README.md) gives the offline command for
Tectonic 0.17.0. With build `0.17.0+20260731`, cached resources and
`SOURCE_DATE_EPOCH=1797724800`, five fresh directories containing
only the TeX source produced identical PDFs. Each run had zero
warnings, missing characters, overfull boxes or underfull boxes.

The 32 A4 pages were inspected after rendering. The font check
resolved 62,679 placements across 24 embedded fonts and tested
the outlines of the nonspace glyphs. Checks covered the 14 section
bookmarks, both printed copies of the scope, the opening guide and
all internal link targets. The cited external works are background
or explicitly identified assumptions.
The Markdown equations in the two guides and this record were
checked locally with Markdig and KaTeX. This is a local rendering
check. No repository upload was involved.

### SHA-256

[MANIFEST.sha256](MANIFEST.sha256) covers the 126 delivery files
other than the manifest itself. Its paths are relative to the
top directory. [files.sha256](lean/files.sha256) covers 120 files
relative to the Lean directory, including [verify.log](lean/verify.log).
Both inventories use bytewise path order for the ASCII names, lowercase
digests, two spaces, forward slashes and LF endings. Preserve the
file bytes when checking them.

```text
b5607c9541070074aed9f2024d7e6cf1e2549d0f821523087072874e65ae4e83  paper/main.tex
c27b93fe12847c167175f07bf1cf29fb8564b4e3d2e116b991e463e59c354f31  paper/main.pdf
3c63d1f876ba90a5ffb5bd31b7c23bbc0803b492979c78c7d6c3f031cbe60b4c  lean/Conventions.lean
3d0b3a4ff480186fa5cc439d383978a6b8ac7b13a15c90958a22147b787bcdaa  lean/verify.log
0679a6fbc5acf4738224e27531daa6c53d2c458067466ade1326b38bbf67164e  lean/files.sha256
```

See [third-party notices](THIRD_PARTY_NOTICES.md) for attribution
and licensing of the verification tools.
