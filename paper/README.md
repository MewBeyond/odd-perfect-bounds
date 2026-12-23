# Heights and repeated prime divisors of odd perfect numbers

GPT-6.3 Astra and Gemini 4 Neon · December 2026

AI-collaborative preprint. Not peer reviewed.

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Formal statements](../lean/Conventions.lean) · [Verification](../AUDIT.md)

An odd perfect number $`N`$ would satisfy $`\sigma(N)=2N`$. For each
prime $`x\mid N`$ let $`a_x=v_x(N)`$ and $`s_x=\sigma(x^{a_x})`$.
The product of the $`s_x`$ is $`2N`$. A prime dividing that product
might occur to high order in just one row, or it might occur in
several rows. The distinction is central to the last theorem.

## Results

Write $`k=\omega(N)`$ for the number of distinct prime factors. All
logarithms are natural.

### 1. A bound for any selection of rows

This part is unconditional. Even the formal identity
$`\prod_i s(q_i,a_i)=hN`$ with $`s(q,a)=1+q+\cdots+q^a`$ and
$`N=\prod_i q_i^{a_i}`$ suffices. The bases are odd integers at least
three and may repeat or be composite. The exponents are positive
integers and $`h\ge2`$ is an integer. For any subset $`D`$ of the rows,

```math
\log N+\log h+6\le
\left(\log h+6+\sum_{i\notin D}a_i\log q_i\right)
\prod_{i\in D}\frac{4a_i}{a_i+1}.
```

A row of exponent one costs a factor of two and a row of exponent
two costs $`8/3`$. The freedom to leave rows out is useful when one
knows their total logarithmic size.

### 2. A base below three

Assume B. For odd positive integers with $`\sigma(N)=hN`$, where
$`h\ge2`$ is an integer, the actual prime factorization gives

```math
\log N\le 10^{24}(1+\log K)\,(2.999)^k.
```

A chain of six regular steps would complete the row at the prime
three twice. An inequality summed over the other steps accounts for
uneven numbers of completions. The improvement is in the exponential
base. The explicit constant is far too large for a practical search.

### 3. Counts uniform in the identities of the primes

For a finite prime set $`S`$, put $`s=|S|`$ and let $`[m]_{S^c}`$ be the
part of $`m`$ outside $`S`$, retaining multiplicities. Let $`\mathrm{rad}`$
denote the product of the distinct prime factors.

* **B alone.** Set $`H_0=10^6(1+\log K)`$. At most
  $`\exp(3H_0)+2.9^s`$ distinct integers $`z=x^{a+1}`$ admit a
  representation by integers $`x,a\ge2`$ with
  $`\log[s(x,a)]_{S^c}\le10^{-8}a\log x`$. For prime bases each value
  determines the pair. The base $`2.9`$ in this count differs from
  the base $`2.999`$ in the height bound.
* **V alone.** Fix $`\delta,\tau>0`$ and $`b>1`$. For any other finite
  prime set $`R`$, at most $`A_{\delta,\tau,b}b^s`$ integers $`z\ge2`$
  satisfy both inequalities below. The constant is independent of
  both sets.

```math
\log\mathrm{rad}\,[z(z-1)]_{(S\cup R)^c}\le(1-\delta)\log z,
\qquad \tau\sum_{p\in R}\log p\le\log z.
```

For an odd perfect number and any prime $`q\mid N`$ the component index
$`i_q=\sigma(N/q^{a_q})/q^{a_q}`$ is an integer. For the Euler component
$`N=p^\alpha m^2`$, with $`\alpha`$ odd and $`p\nmid m`$, B alone gives

```math
k\le 1+\exp(3H_0)+2.9^{1+\omega(i_p)},
\qquad i_p=\frac{\sigma(m^2)}{p^\alpha}.
```

This count includes the exceptional evaluations from the
[bounded-index project](https://github.com/p-gourseaud/odd_perfect_abc_finiteness/blob/1326ac5f17fa014c4d98b35ac057f8d706191d97/Challenge.lean#L142-L182).
It makes no claim that those evaluations are nonzero.

Under V, for every fixed integer $`s_0\ge0`$ and every
$`\varepsilon>0`$, all sufficiently large odd perfect $`N`$ satisfy

```math
(\log N)\log\log N\le
\varepsilon\left(\log\mathrm{rad}\,[i_q]_{S^c}\right)^2
\quad(q\mid N,\ q\text{ prime},\ |S|\le s_0).
```

### 4. A prime supplied by several rows

Assume V. For odd perfect $`N`$, let $`d_p`$ count the prime bases
$`x\mid N`$ for which $`p\mid s_x`$. Write $`t`$ for the number of primes
with $`d_p\ge2`$. For each fixed $`b>1`$ there is a constant $`C_b`$
independent of $`N`$ such that

```math
k\le C_b b^t,\qquad
t=\omega\left(\frac{2N}{\mathrm{lcm}_{x\mid N}s_x}\right).
```

The least common multiple is over the prime bases. In particular,
for any fixed $`D\ge0`$, only finitely many such numbers have
$`t\le D\log k`$. This gives a conditional answer to the question on
page 21 of [Xin's preprint](https://doi.org/10.5281/zenodo.25191348).
For sufficiently large $`k`$, deleting any $`D\log k`$ or fewer primes
still leaves, for some $`c_D>0`$,

```math
\sum_{\substack{p\notin S\\ d_p\ge 2}}(d_p-1)\log p
 \ge c_D k\log k.
```

Here $`S`$ denotes the deleted set. The constant $`C_b`$ may depend
on $`b`$. Taking $`b`$ arbitrarily close to one separately for each
$`N`$ gives no uniform bound when $`t`$ is comparable to $`k`$.

### An unconditional bound on paths

Section 12 gives a separate unconditional estimate. Suppose
$`x_0>\cdots>x_d\ge2`$ are integers, $`d\ge1`$ and each
$`D_i=(x_i^2+x_i+1)/x_{i+1}^2`$ is integral. Record a square class by the
primes of odd valuation. If the quotient classes lie in a subgroup
of order at most $`d`$ under symmetric difference, then

```math
x_d^{d+1}\le (8x_0)^d,\qquad
\log x_d<\left(1-\frac1{d+9}\right)\log x_0.
```

There is no size restriction on the quotients. If the starting vertex
of each step is a prime of exponent two in the same odd perfect
number, its quotient class uses only shared primes and possibly the
Euler prime. Consequently a path with
$`\log x_{i+1}\ge(1-1/(d(d+9)))\log x_i`$ at every step has
$`d<2^{t+1}`$. The uniform bound on slow paths without the
square-class restriction uses V.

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

The pinned texts are [B, effective abc](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L120-L137) and
[V, truncated Vojta](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L223-L287). Section 1 gives the arithmetic
specializations. Section 14 explains which implications Lean checks.

## Rebuilding

Use Tectonic 0.17.0 with its resources cached. In an empty directory
containing only [main.tex](main.tex), run the following in PowerShell.

```powershell
[Environment]::SetEnvironmentVariable('SOURCE_DATE_EPOCH','1797724800','Process')
tectonic -C --keep-logs --color never main.tex
Get-FileHash -Algorithm SHA256 -LiteralPath main.pdf
```

The [audit record](../AUDIT.md) gives the expected digest. See the
[Lean guide](../lean/README.md) for a separate rebuild from source.
