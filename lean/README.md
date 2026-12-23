# Heights and repeated prime divisors of odd perfect numbers

This is a standalone Lean 4.24.0 development. Start with
[Conventions.lean](Conventions.lean) for the four statements and
[the paper](../paper/main.pdf) for the arguments. The files under
[Odd](Odd) contain the proofs.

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

The two source statements are [effective abc](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L120-L137) and
[truncated Vojta](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L223-L287). Lean checks the implications from
[`OPN.BInput`](Odd/BInput.lean) and [`OPN.VInput`](Odd/VInput.lean).
Both are one-field propositions. `OPN.Article.read_B` and
`OPN.Article.read_V` expand the fields. The reduction of the second
source from geometry to its arithmetic instance is explained in the
paper. Lean starts at the arithmetic instance. It does not verify
either source manuscript.

In V the same polynomial and constant must work for every tuple in the
fixed dimension and tolerance, including tuples with repeated entries.
No variable prime set enters this hypothesis. The radical is taken
**once on the product**. For a tuple $`z_1,\ldots,z_j`$ with each
$`z_i\ge 2`$ and $`P(z_1,\ldots,z_j)\ne 0`$, the inequality reads

```math
(1-\eta)\sum_i \log z_i
 \le \sum_{p\,\mid\,\prod_i z_i(z_i-1)} \log p+C.
```

Here $`j\ge 1`$, $`\eta`$ is rational and positive, $`P`$ is a nonzero
polynomial over the rationals, and $`C`$ is a positive integer. The sum
on the right runs over primes. The parameter $`K`$ in B is a real
number defined by iteration. Its enormous size prevents using the
effective bounds as practical cutoffs.

## Main entry points

Names in the table are relative to `OPN`. The two parts of Theorem 3
are separate implications.

| Statement | Proofs to inspect | Assumption |
| --- | --- | --- |
| Formal products, including deletion of any rows | `Article.one`, `Table.profile`, `Table.deletion_number`, `desc_example` | None |
| Odd multiperfect numbers with integer multiplier at least two | `Article.two`, `Table.Genuine.no_six`, `Table.Genuine.saved` | B |
| Distinct power values with residual multiplicity | `Article.three_B`, `Article.prime_pairs_B`, `count_values`, `effective_signatures` | B |
| Joint contact count with two prime sets | `Article.three_V`, `Article.prime_pairs_V`, `all_sparse`, `subexp_signatures` | V |
| Supplying a prime in at least two different rows | `Article.quotient_eq`, `Article.two_suppliers`, `Meet.shared_iff` | None |
| Moving repeated primes and weighted deletion | `Article.four`, `Article.four_general`, `Article.four_finite`, `Article.four_mass`, `Article.four_diffuse` | V |
| Square classes and unconditional decrease | `Article.class_block`, `Chain.root_gap`, `Chain.bounded_prefix`, `Meet.equal_class_example`, `Article.slow_rows` | None |
| Uniform path length without a class restriction | `Chain.finite_slope`, `Chain.bounded_labels` | V |
| Euler index with no exceptional polynomial test | `Article.uniform_index`, `no_exclusions` | B |
| Index at any component | `Article.all_indices_B`, `Article.all_indices_V` | B or V separately |
| Counts over all sublengths and moving length primes | `effective_lengths`, `effective_volume`, `subexp_lengths`, `subexp_volume` | B or V separately |
| Size and radical of the residual index | `effective_spread`, `effective_radical`, `subexp_spread`, `subexp_radical` | B or V separately |
| Uniform divergence at the square root scale | `Article.uniform_radical`, `index_divergence` | V |

For an odd perfect number $`N`$, the index at a prime $`q\mid N`$ is $`\sigma(N/q^{a_q})/q^{a_q}`$, where
$`a_q`$ is the exponent in the prime factorization. The proof of exact
division is `opn.index_divides`. For the Euler component the index
is $`\sigma(m^2)/p^\alpha`$ with $`N=p^\alpha m^2`$, $`p`$ prime, $`\alpha`$ odd and $`p\nmid m`$.
The equivalence `perfect_iff` uses Mathlib's `Nat.Perfect`.
Theorem 3B counts values $`x^{a+1}`$ once, even for composite bases.
The corresponding count of pairs uses prime bases to ensure injectivity.

For the unconditional estimate on paths, a square class is the set of
primes with odd valuation. The operation is symmetric difference.
A step has $`2\le y<x`$ and $`y^2\mid x^2+x+1`$. If the classes of the
quotients of $`d\ge 1`$ steps belong to a subgroup of order at most $`d`$,
then $`x_d^{d+1}\le(8x_0)^d`$ and some step satisfies

```math
\log y < \left(1-\frac{1}{d(d+9)}\right)\log x.
```

The proof bounds the difference of two sums of square roots by splitting
at one prime at a time. It permits repeated classes and a vanishing
conjugate difference. No bound on the quotients is assumed. The later
claim of an absolute limit on the length of slow paths uses V.

## Reproducing the checks

Use a Lean 4.24.0 executable and a built Mathlib v4.24.0 with its
matching dependencies. Supply the library directories via `LEAN_PATH`
or `-MathlibPath`, separated by the platform path separator. Include
only the library directories. The script rejects existing project
objects on that path. All proof sources and certificates are here.
No network, custom plugin or project cache is required.

From this directory run either command on Windows.

```powershell
powershell.exe -NoProfile -ExecutionPolicy Bypass -File .\verify.ps1 -Jobs 4
pwsh -NoProfile -ExecutionPolicy Bypass -File .\verify.ps1 -Jobs 4
```

The script takes `-Lean` for an explicit executable, `-Threads` for
the number of threads per Lean process and `-Jobs` for the number of
concurrent compilers. Each invocation uses a new empty directory
beside the source tree and removes its temporary objects on exit.
The compiler flags are `--trust=0 -DwarningAsError=true`.

1. The default mode verifies [files.sha256](files.sha256), checks
   module order and compiles the 113 modules including `Conventions`.
2. [Check.lean](Check.lean) prints definitions, statements and
   foundation reports for all 711 named proofs. The script compares
   the proof names against the sources, in order.
3. [Kernel.lean](Kernel.lean) imports only the external library modules
   into a fresh environment. It replays 1,552 distinct declarations,
   compares repeated theorem records by type and term, checks each
   named proof's type and transitive project dependencies against its
   assigned inputs, then collects the underlying logical principles.
   There are 574 named proofs with neither input, 94 with B and 43
   with V. The standard principles allowed are `propext`,
   `Classical.choice` and `Quot.sound`.
4. The full report must agree byte for byte with [verify.log](verify.log).
   `-HashesOnly` only checks bytes. `-Refresh` regenerates the two
   certificates and is intended for maintainers. Omit both switches
   for an independent rebuild.

See [the audit](../AUDIT.md) for the tested library closure and
[the notices](../THIRD_PARTY_NOTICES.md) for the verification tools.
