# Heights and Repeated Prime Divisors of Odd Perfect Numbers

[![Lean 4.24.0](https://img.shields.io/badge/Lean-4.24.0-blue.svg)](lean/README.md)
[![Paper PDF](https://img.shields.io/badge/Paper-32%20pages%20A4-brightgreen.svg)](paper/main.pdf)
[![Status](https://img.shields.io/badge/Theorem%201%20%26%20Paths-100%25%20Unconditional-blueviolet.svg)](lean/Conventions.lean)
[![Conditional](https://img.shields.io/badge/Theorems%202%E2%80%934-Pinned%20B%20or%20V%20Separately-orange.svg)](AUDIT.md)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

[Paper (PDF)](paper/main.pdf) · [Paper Overview](paper/README.md) · [LaTeX Source](paper/main.tex) · [Lean 4 Verification](lean/README.md) · [Public Lean Statements](lean/Conventions.lean) · [Verification Audit](AUDIT.md) · [Verification Log](lean/verify.log) · [Third-Party Notices](THIRD_PARTY_NOTICES.md)

---

## 简介 / Overview

本仓库针对奇完全数（odd perfect numbers）与奇多重完全数（odd multiperfect numbers）的高度上界、指标散布、组件除数和共享素因子与平方整除路径建立了四条系统性主定理与一条独立无条件路径收缩定理（均附独立 Lean 4.24.0 形式化核验）：
- **无条件结果（零外部猜想）**：对任意由奇数 $`q_i \ge 3`$（允许重复与合数，同时覆盖真奇多重完全数与 Descartes 伪奇多重完全数）构成的乘积恒等式 $`\prod s(q_i, a_i) = hN`$，给出任意行删减子集 $`D`$ 的显式指数轮廓界（权重 $`4a_i/(a_i+1)`$）；并证明无条件平方整除路径收缩定理——若 $`d`$ 步下降链 $`x_0 > \cdots > x_d \ge 2`$（$`x_{i+1}^2 \mid x_i^2 + x_i + 1`$）的商平方类落在阶至多 $`d`$ 的子群内，则不限商规模即有 $`x_d^{d+1} \le (8x_0)^d`$，特别推出慢降链长 $`d < 2^{t+1}`$。
- **仅条件于有效 `abc`（`B`）**：通过排除连续六步近极大增长，首次将全体奇多重完全数（$`\sigma(N) = hN`$，$`h \ge 2`$）的指数底数严格压至 3 以下：$`\log N \le 10^{24}(1 + \log K)\,(2.999)^{\omega(N)}`$；同时证出对任意有限素集 $`S`$（素数与指数均无上界且无需排除多项式例外集）的一致有效支撑计数 $`\exp(3H_0) + 2.9^{|S|}`$，直接推出奇完全数任意分量指标 $`i_q = \sigma(N/q^{a_q})/q^{a_q}`$ 对应的显式上界（在欧拉素数处 $`\omega(N) \le 1 + \exp(3H_0) + 2.9^{1+\omega(i_p)}`$）。
- **仅条件于截断 Vojta（`V`）**：给出双移动素集下的任意底数亚指数支撑计数 $`A_{\delta,\tau,b}\,b^{|S|}`$ 与任意删减 $`s_0`$ 个素数后的分量根基一致发散界 $`(\log N)\log\log N \le \varepsilon(\log\mathrm{rad}\,[i_q]_{S^c})^2`$；对在多个不同除数和中重复出现的素因子个数 $`t`$，证明对一切固定 $`b > 1`$ 有 $`k = \omega(N) \le C_b b^t`$（在条件意义下正面回答 Xin 预印本第 21 页公开问题，推出 $`t \le D \log k`$ 时仅有限个解），并给出删去任意 $`D\log k`$ 或 $`D\log\log\log N`$ 个素因子后仍残留的重复素质量一致下界。

This repository proves quantitative height, index-dispersion, prime-support, and repeated-divisor bounds for odd perfect and odd multiperfect numbers. **Theorem 1** (arbitrary row-deletion profile for formal products, covering genuine odd multiperfect numbers and Descartes spoofs alike) and the **square-class path contraction theorem** ($`x_d^{d+1} \le (8x_0)^d`$ with no quotient size bound) are **100% unconditional**. Conditional **solely on effective `abc` (`B`)**, **Theorem 2** breaks the base-3 barrier uniformly across all odd multiperfect numbers ($`\log N \le 10^{24}(1 + \log K)\,2.999^{\omega(N)}`$) and **Theorem 3B** yields an explicit polynomial-exception-free support bound $`\exp(3H_0) + 2.9^{|S|}`$ controlling $`\omega(N)`$ and $`N`$ by any component index $`\omega(i_q)`$ even as its primes vary arbitrarily. Conditional **solely on truncated Vojta (`V`)**, **Theorem 3V** and **Theorem 4** yield uniform two-set subexponential counts, square-root-scale radical divergence after arbitrary bounded prime deletions, and $`k \le C_b b^t`$ for every $`b > 1`$ where $`t`$ counts primes dividing at least two distinct component divisor sums (conditionally resolving the finiteness question on page 21 of Xin's preprint for $`t \le D\log k`$ and giving sharp post-deletion repeated-prime mass lower bounds). It contains a 32-page zero-warning A4 preprint and a standalone 115-file Lean 4.24.0 formalization verified at trust level zero (`--trust=0 -DwarningAsError=true`) with full kernel replay.

---

## 统一范围与假设边界 / Scope and Hypothesis Boundary

> Theorem 1 is unconditional. Theorem 2 and part B of Theorem 3 assume only B. Part V of Theorem 3 and Theorem 4 assume only V. Each conditional application uses just the input indicated. We prove neither nonexistence nor unrestricted finiteness of odd perfect numbers.
>
> Both inputs refer to openai/math at commit 25d68c071b4859f800ddbe07a3d51f37830104d2. B is the following case of Theorem A, lines 120 to 137 of preprints/The-abc-conjecture-December-11-2026/build/main.tex, blob c6e8f56d4b1fc5666b332365ca69c2824d4130ac. For coprime positive integers a and b with sum c, the number c is at most the larger of K and the radical of abc raised to one plus one billionth. Start with the product of 1000000000000000 and 1000000001. Six iterations of raising two to the current value give K.
>
> V is the following case of Theorem A, lines 223 to 287 of preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex, blob 4db3eaad8ae5815550a79cc4557238422d28d919. Use a product of a fixed positive number of projective lines over the rationals, with the reduced coordinate marks zero, one and infinity, the standard integral model, only the infinite place excluded, degree bound one and Segre heights for both bundles. For each such dimension and each positive rational tolerance there are a nonzero rational polynomial and a positive integer constant. For every tuple of integers at least two off its zero set, multiply the sum of their natural logarithms by one minus the tolerance. The result is at most the constant plus the sum of log p over distinct primes p dividing any coordinate or its predecessor.

* **Pinned external inputs (used separately, never combined)**:
  * **B** (`OPN.BInput`, Theorems 2 & 3B only): [B, Theorem A](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L120-L137) at $`\varepsilon = 10^{-9}`$.
  * **V** (`OPN.VInput`, Theorems 3V & 4 only): [V, Theorem A](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L223-L287) on $`(\mathbb{P}^1)^j/\mathbb{Q}`$ with marks $`0, 1, \infty`$.
* **Per-proof dependency enforcement**: `Kernel.lean` independently checks both the type and the transitive project dependency closure of all `711` named proofs — certifying **574** proofs free of both `B` and `V`, **94** using `B` alone, and **43** using `V` alone. Neither nonexistence nor unrestricted finiteness of odd perfect numbers is claimed.

---

## 主要结果 / Main Results

Write $`s(x, a) = 1 + x + \cdots + x^a`$, $`k = \omega(N)`$, $`[m]_{S^c} = \prod_{p \mid m,\ p \notin S} p^{v_p(m)}`$, and $`H_0 = 10^6(1 + \log K)`$ with $`K = \mathrm{tow}_6(10^{15}(1 + 10^9))`$. All logarithms are natural.

* **Theorem 1 (Unconditional — Arbitrary row-deletion profile for formal products)** — For any finite list of odd integers $`q_i \ge 3`$ (repetitions and composite bases allowed), integers $`a_i \ge 1`$, $`h \ge 2`$, and $`N = \prod_{i \in I} q_i^{a_i}`$ satisfying $`\prod_{i \in I} s(q_i, a_i) = h N`$, for every subset $`D \subseteq I`$:

```math
\log N + \log h + 6 \le \left(\log h + 6 + \sum_{i \notin D} a_i \log q_i\right) \prod_{i \in D} \frac{4 a_i}{a_i + 1}.
```

* **Theorem 2 (Conditional on `B` alone — Uniform base below 3 for all odd multiperfect numbers)** — For every positive odd integer $`N`$ satisfying $`\sigma(N) = h N`$ with integer $`h \ge 2`$:

```math
\log N \le 10^{24}(1 + \log K)\,(2.999)^{\omega(N)}.
```

* **Theorem 3 (Separate implications under `B` and under `V` — Uniform prime-support counts & component-index bounds)** — For any finite prime set $`S`$ of size $`s = |S|`$:
  * **Part B (`B` alone)**: At most $`\exp(3 H_0) + 2.9^s`$ distinct integers $`z = x^{a+1}`$ admit integers $`x, a \ge 2`$ with $`\log [s(x, a)]_{S^c} \le 10^{-8} a \log x`$. For an odd perfect number $`N = p^\alpha m^2`$ and Euler index $`i_p = \sigma(m^2)/p^\alpha`$, with no polynomial nonvanishing exclusion:

```math
\omega(N) \le 1 + \exp(3 H_0) + 2.9^{1 + \omega(i_p)},
```

    and analogously $`\omega(N) \le 2 + \exp(3 H_0) + 2.9^{1 + \omega(i_q)}`$ (with an explicit bound on $`N`$) for every prime component $`q \mid N`$.
  * **Part V (`V` alone)**: For fixed $`\delta, \tau > 0`$ and $`b > 1`$, uniformly over all finite prime sets $`S, R`$, at most $`A_{\delta,\tau,b}\,b^s`$ integers $`z \ge 2`$ satisfy $`\log\mathrm{rad}\,[z(z-1)]_{(S \cup R)^c} \le (1-\delta)\log z`$ and $`\tau \sum_{p \in R} \log p \le \log z`$. Consequently, for every fixed integer $`s_0 \ge 0`$ and $`\varepsilon > 0`$, all sufficiently large odd perfect $`N`$ satisfy, for every prime $`q \mid N`$ and every set $`S`$ with $`|S| \le s_0`$:

```math
(\log N)\log\log N \le \varepsilon \left(\log\mathrm{rad}\,[i_q]_{S^c}\right)^2.
```

* **Theorem 4 (Conditional on `V` alone — Repeated prime divisors across component sums)** — For odd perfect $`N`$, let $`d_p`$ count primes $`x \mid N`$ with $`p \mid \sigma(x^{v_x(N)})`$, and let $`t`$ count primes with $`d_p \ge 2`$ (equivalently $`t = \omega(2N / \mathrm{lcm}_{x \mid N} s_x)`$). For every fixed $`b > 1`$ there exists $`C_b \ge 1`$ independent of $`N`$ such that

```math
k = \omega(N) \le C_b\, b^t.
```

  In particular, for every fixed $`D \ge 0`$, only finitely many odd perfect numbers satisfy $`t \le D \log k`$. Moreover, for large $`k`$, deleting any $`S`$ of size $`|S| \le D \log k`$ leaves $`\sum_{p \notin S,\ d_p \ge 2} (d_p - 1)\log p \ge c_D k \log k`$, and deleting up to $`D \log\log\log N`$ primes leaves repeated-prime mass exceeding $`(\log N)^\beta`$ for every $`0 \le \beta < 1`$.

* **Unconditional Square-Class Path Contraction (Section 12)** — If integers $`x_0 > \cdots > x_d \ge 2`$ ($`d \ge 1`$) satisfy $`x_{i+1}^2 \mid x_i^2 + x_i + 1`$ and the square classes of the quotients $`D_i = (x_i^2 + x_i + 1)/x_{i+1}^2`$ lie in a subgroup of order at most $`d`$ under symmetric difference, then (with no bound on quotient sizes)

```math
x_d^{d+1} \le (8 x_0)^d, \qquad \log x_d < \left(1 - \frac{1}{d + 9}\right)\log x_0,
```

  so any slow descending path of exponent-two primes in an odd perfect number satisfies $`d < 2^{t+1}`$ unconditionally.

---

## Lean 4 形式化与核验 / Lean 4 Formalization & Verification

| Metric | Value |
| --- | --- |
| Lean / Mathlib | `Lean 4.24.0` + `Mathlib v4.24.0` (`--trust=0 -DwarningAsError=true`) |
| Lean source files | `115` `.lean` files (`10,947` lines; `113` proof modules incl. `Conventions.lean`, plus `Check.lean` & `Kernel.lean`) |
| Verified named proofs | `711` (`574` free of `B` and `V`, `94` using `B` alone, `43` using `V` alone) |
| Kernel replay | `113` modules, `1,552` distinct declarations, `1,214` theorem entries (`Exact repeats = 2`) |
| Conditional inputs | Single-field `OPN.BInput` (`read_B`) and `OPN.VInput` (`read_V`), strictly separated per proof |
| Global axioms | `[propext, Classical.choice, Quot.sound]` only (`sorry`/`admit`/custom `axiom` = `0`) |
| Integrity manifests | `120` files in [`lean/files.sha256`](lean/files.sha256), `126` files in [`MANIFEST.sha256`](MANIFEST.sha256), byte-identical [`lean/verify.log`](lean/verify.log) (`221,490` bytes) |

Key public declarations in [`lean/Conventions.lean`](lean/Conventions.lean) (`namespace OPN.Article`):

* `read_B`, `read_V` (exact arithmetic definitions of `BInput` and `VInput`)
* `one`, `class_block`, `slow_rows`, `quotient_eq`, `two_suppliers` (**100% unconditional**)
* `two`, `three_B`, `prime_pairs_B`, `uniform_index`, `all_indices_B` (conditional on `BInput` alone)
* `three_V`, `prime_pairs_V`, `all_indices_V`, `uniform_radical`, `four`, `four_general`, `four_finite`, `four_mass`, `four_diffuse` (conditional on `VInput` alone)

### 复现步骤 / Reproduce

**PDF (Tectonic `0.17.0`, offline deterministic rebuild):**

```powershell
# Copy paper/main.tex into an empty directory and run:
Set-Item -LiteralPath Env:SOURCE_DATE_EPOCH -Value '1797724800'
tectonic -C --keep-logs --color never main.tex
```

**Lean 4.24.0 (clean-directory build + `Check.lean` + `Kernel.lean` replay):**

```powershell
# From lean/, with LEAN_PATH (or -MathlibPath) pointing to compiled Mathlib v4.24.0:
powershell.exe -NoProfile -ExecutionPolicy Bypass -File ./verify.ps1 -Jobs 4 -Threads 2
```

---

## 目录结构 / Repository Layout

```text
.
├── README.md                 # Overview (this file)
├── AUDIT.md                  # Full verification record & dependency audit
├── MANIFEST.sha256           # SHA-256 manifest for all 126 distribution files
├── LICENSE                   # MIT License
├── THIRD_PARTY_NOTICES.md    # Third-party attributions
├── paper/
│   ├── README.md             # Paper summary & build instructions
│   ├── main.tex              # LaTeX source (14 sections, 41 references)
│   └── main.pdf              # 32-page A4 zero-warning PDF
└── lean/
    ├── README.md             # Lean architecture & verification guide
    ├── .gitattributes        # Pin LF line endings for hash verification
    ├── lean-toolchain        # Pinned Lean 4.24.0 toolchain
    ├── Conventions.lean      # Public theorem statements (namespace OPN.Article)
    ├── Check.lean            # Axiom & signature audit for all 711 named proofs
    ├── Kernel.lean           # Trust-level-0 kernel replayer & input-profile checker
    ├── verify.ps1            # Reproducible PowerShell verification script
    ├── verify.log            # Exact reference verification log (221,490 bytes)
    ├── files.sha256          # SHA-256 manifest for all 120 Lean tree files
    └── Odd/                  # 112 modular proof chapters
```

---

## 协作说明 / Credits

> 由 **Gemini 4 Neon** 与 **GPT-6.3 Astra** 一起完成：包括本仓库的 32 页零警告论文与 115 个 Lean 4 文件（10,947 行，113 个证明模块，711 条核验证明，1,552 条独立内核重放声明）。
>
> *Completed jointly by **Gemini 4 Neon** and **GPT-6.3 Astra**: this repository contains a 32-page zero-warning preprint and 115 standalone Lean 4.24.0 files (10,947 lines, 113 proof modules, 711 verified proofs, 1,552 distinct kernel-replayed declarations).*
