# Two-regime marked tent law, parent-class splitting, and cubic-slope envelopes for Behrend's constant

**Zachary J. Lewis** | Independent researcher

[zachthinksmedia@gmail.com](mailto:zachthinksmedia@gmail.com) | December 2026

[Read the paper](two-regime-tower.pdf) | [LaTeX source](two-regime-tower.tex) | [Exact verifier](verify.py) | [Lean checks](lean/README.md)

## Result

Let $r_3(N)$ be the maximum cardinality of a subset of $\{1, \dots, N\}$
containing no three distinct integers in arithmetic progression, and let
$C_{4c}$ and $C_{\mathrm{nat}} = C_{4c}\sqrt{\ln 2}$ denote the binary- and
natural-logarithm Behrend exponent constants defined by

$$
r_3(N) \ge N \cdot 2^{-(C_{4c} + o(1))\sqrt{\log_2 N}}
= N \exp\left(-(C_{\mathrm{nat}} + o(1))\sqrt{\ln N}\right).
$$

This paper constructs an explicit recursive torus tower with certified volume
growth rate $\lambda = 58{,}051{,}852{,}769 / 10^{11} = 0.58051852769$,
establishing

$$
C_{4c} \le \sqrt{8\log_2(1/\lambda)} < 2.505331885964 < 2.505331886,
$$

$$
C_{\mathrm{nat}} \le \sqrt{8\ln(1/\lambda)} < 2.085825614140 < 2.085825615.
$$

This breaks below $2.505331890$ for the first time. Relative to our prior
linear-slope dual-phase tower (`slope-memory-tower`,
$\lambda = 0.580518525$, $C_{4c} < 2.505331897$, 12-decimal $2.505331896637$),
this improves $\lambda$ by $\Delta\lambda = +2.69 \times 10^{-9}$, improves
$C_{4c}$ by $\Delta C_{4c} = -1.067 \times 10^{-8}$ (11 units in the 9th
decimal place), improves $C_{\mathrm{nat}}$ by
$\Delta C_{\mathrm{nat}} = -8.89 \times 10^{-9}$, and strictly surpasses
`slope-memory-tower`'s own 2D $(x, h)$ continuum eigenvalue ceiling
($\approx 0.5805185260$). Relative to `premarked-tower`
($\lambda = 0.580518489$) and Donahue v3 ($\lambda = 0.580518449$, 2D
continuum ceiling $\approx 0.5805184508$), this improves $\lambda$ by
$+3.869 \times 10^{-8}$ and $+7.869 \times 10^{-8}$ ($+7.689 \times 10^{-8}$
above Donahue v3's 2D ceiling). Erdos Problem #142 remains open.

## Comparison with prior bounds

| Construction | Certified $\lambda$ | Certified $C_{4c}$ | Certified $C_{\mathrm{nat}}$ |
|---|---:|---:|---:|
| Behrend (1946); Elkin (2011); Green-Wolf (2010) | - | $2\sqrt{2} \approx 2.82843$ | $2.35482$ |
| Elsholtz-Hunter-Proske-Sauermann (2024) | - | $2.66654$ | $2.22004$ |
| Elsholtz-Roth (Nov 2026) | - | $2.60685$ | $2.17035$ |
| Bendkule $K = 5$ (Dec 13, 2026) | $0.560302979$ | $2.585685104$ | $2.152724056$ |
| Lewis signed-displacement tower (Dec 14, 2026) | $0.580517000$ | $2.505337948$ | $2.085830661$ |
| Gu row-memory (PR #840, Dec 15, 2026) | $0.580518040$ | $2.505333822$ | $2.085827226$ |
| Donahue PR #860 (Dec 15, 2026) | $0.580518344$ | $2.505332615$ | $2.085826221$ |
| Kawane sigma-asymmetric (PR #865, Dec 15, 2026) | $0.580518375$ | $2.505332492$ | $2.085826119$ |
| Donahue signed memory (PR #932, Dec 16, 2026) | $0.580518412$ | $2.505332346$ | $2.085825997$ |
| Donahue v3 marked memory (Dec 16, 2026) | $0.580518449$ | $2.505332199$ | $2.085825875$ |
| Donahue v3 2D $(x, h)$ continuum ceiling | $\approx 0.5805184508$ | $\approx 2.505332191$ | $\approx 2.085825868$ |
| Lewis `premarked-tower` ($K = 18$, Dec 16, 2026) | $0.580518489$ | $< 2.505332040$ | $< 2.085825742$ |
| Lewis `slope-memory-tower` ($K = 31$, Dec 16, 2026) | $0.580518525$ | $< 2.505331897$ | $< 2.085825624$ |
| **This work (Two-regime split-class tower, $K = 47$)** | **$0.58051852769$** | **$< 2.505331886$** | **$< 2.085825615$** |

## Reading the argument

1. **Section 1.** States Theorem 1.1, compares prior Entry 4c records, and
   summarizes the four coupled breakthroughs: the two-regime marked tent law
   with exact phase transition at knot $t_* = 7T/24$, parent-class splitting
   ($\mathrm{cls} \in \{0, 1\}$) eliminating the $4 d_0$ memory tax on unmarked
   parents while merging identically on Regime II, the extended 47-tier
   dual-phase split-class pre-marked ladder at $n = 98{,}304$, and the cubic
   concave slope envelope $M(u)$ with unified $m_4(s) h^4 + m_5 h^5$ and
   minimax quadratic $S$-proxy.
2. **Section 2.** Specifies all exact rational parameters at $n = 98{,}304$,
   the four two-regime tent vertices, and Table 2 with all 47 split-class
   pre-marked tiers (27 Phase I with $d_k = 0$ and 20 Phase II with $d_k > 0$),
   defines the 6-tuple state space $s = (x, t, \sigma, h, k, \mathrm{cls})$
   and recursive sets $K_d(s)$, and certifies split-class parent lower bounds
   ($x_{\min}^{(0)}$ vs. $x_{\min}^{(1)}$ across all 99 classes in
   $\mathcal{P}_1$), continuous all-$t$ domain preservation across all 3 affine
   marked pieces, $|h'| \le \kappa$, no-wraparound $w \in (-1/10, 9/10)$, and
   split-class selector `p`-independence.
3. **Section 3.** Proves generalized triple-sum exclusion with parent-class
   splitting across arbitrary heterogeneous state mixtures (Lemma 3.1), Carry
   $-1$ elimination with exact split-class linear-$x'$ cancellation
   (Lemma 3.2), and compact trimming excising $z_1, \dots, z_{47}, 1/2, 1/2 + t_*, 1/2 + T$
   with a quantitative height function (Lemma 3.3).
4. **Section 4.** Defines the positive volume operator and non-circular
   two-stage split-class test function with single Stage-1 profile
   $\widetilde{W}^{(0)}$, proves the cubic-slope / quartic-quintic / quadratic
   $S$-proxy reduction and $x_*$-jump elimination (Proposition 4.1), strict
   concavity of all 94 pre-marked profiles $G_k^{(c)}$ (Proposition 4.2), and
   the two-region chord allowance at $\Lambda - \lambda = 8.2 \times 10^{-11}$
   with piece-by-piece two-regime marked concavity handling both signs of
   $K_{\mathrm{acc}}(t)$ (Proposition 4.3), yielding
   $|K_d(0, 0, +1, 0, 0, 0)| \ge \frac{1}{10}\lambda^{d-1}$.
5. **Section 5.** Transfers the torus bound to 3-AP-free subsets of
   $\{1, \dots, N\}$ via the Green-Wolf random affine map modulo odd
   $Q > N^{1/h}$ and converts $\lambda$ to $C_{4c}$ and $C_{\mathrm{nat}}$
   via the exact 24-term `atanh` series.
6. **Section 6.** Summarizes proved structural obstructions on nearby
   torus-tower families (base-$q$ dilation invariance, two-sided reflection
   capacity $\le 2/3$, two-species reduction, 2D hexagonal $A_2$ lattice
   bound $\sqrt{13/24}$, saturation of higher-order ordinary memory, and
   surpassing `slope-memory-tower`'s 2D continuum ceiling).
7. **Section 7.** Documents `verify.py`, the 31 standalone Lean 4.33.1
   declarations, and the verification scope and disclosure.

## Reproduction

### Rebuild the PDF

Use either Tectonic or a standard pdfLaTeX installation with Latin Modern
fonts. The LaTeX source is pure 7-bit ASCII, embeds the bibliography, and
requires no shell escape or external figures:

```sh
tectonic two-regime-tower.tex
```

or

```sh
pdflatex -no-shell-escape -halt-on-error two-regime-tower.tex
pdflatex -no-shell-escape -halt-on-error two-regime-tower.tex
```

### Reproduce the exact rational checks

Run the following with Python 3.9 or later (standard library only, zero
external packages, zero float literals, zero `float()` calls, zero float stdlib
calls, and zero literal `int/int` divisions across all 393 division nodes):

```sh
python3 -I -B verify.py --controls --sanity
```

This runs the 85-turn exact fixed-point certifier at $n = 98{,}304$ (including
independent uncached direct replay of all 50 marked and 282 pre-marked
evaluations = 332 Stage-2 knot checks, reproducing canonical JSON witness
SHA-256 `911e5b8f12e5731356e8907ee95b1b401d7da229da88fca37f307ea98b1aa86b`),
rejects all 16/16 adversarial negative controls, and runs the exact-rational
finite-depth 3-AP-freeness sanity tests across $d = 1, 2, 3, 4$. Expected
output (aside from wall-clock elapsed seconds) is recorded in
[verification.txt](verification.txt).

### Reproduce the selected Lean 4 checks

Run the following with Lean 4.33.1 available (no Mathlib checkout required):

```sh
sh lean/check.sh
```

[Verification notes](lean/README.md) map the manuscript to all 31 formal
declarations across `TwoRegimeGeometry.lean` and `ExactLogBounds.lean` (zero
`Classical.choice` in `ExactLogBounds.lean`).
[Recorded output](lean/check-output.txt) includes the toolchain version and
full `#print axioms` reports. File hashes for this copy are in
[SHA256SUMS](SHA256SUMS).

## Status and disclosure

This is an unrefereed preprint and has NOT undergone traditional human peer
review. The written proof has undergone model-assisted adversarial audit.
Human peer review and a complete end-to-end Lean 4 formalization of Theorem
1.1 remain outstanding.

Scope of each verification layer:

- `verify.py` certifies in exact `fractions.Fraction` arithmetic the
  89,617-node fixed-point operator inequality, all 332 Stage-2 split-class
  marked and pre-marked knot evaluations (verified bit-exact by independent
  uncached direct replay), all geometry and concavity checks (including
  continuous all-$t$ marked domain certification and piece-by-piece marked
  concavity across all three affine pieces), the LP-optimal cubic concave slope
  envelope at both `s_lo_cell` and `s_hi_cell`, the continuum quadratic
  `S`-proxy residual, the unified quartic/quintic memory bounds, the signed
  linear-density chi bounds, `x_dagger` cubic dominance and exact jump bound,
  the 24-term `atanh` logarithm conversion, 16/16 adversarial negative
  controls, and exact-rational finite-depth 3-AP-freeness sanity tests for
  $d = 1, 2, 3, 4$.
- Lean 4.33.1 (`lean/`) machine-checks 31 declarations across
  `TwoRegimeGeometry.lean` (23 declarations, including 6 zero-axiom kernel
  `decide` theorems) and `ExactLogBounds.lean` (8 declarations, strictly zero
  `Classical.choice`: 6 zero-axiom kernel `decide` theorems and 2 `[propext]`
  transfer lemmas), covering split-class Case-1 and Case-2 Lemma 3.1 / Lemma
  3.2 identities, two-regime tent vertex consistency at $t_* = 7T/24$, strict
  parent-floor improvement $x_{\min}^{(0)} > x_{\min}^{(1)}$, all 47 tiers
  across both classes and all 99 parent classes in $\mathcal{P}_1$, marked
  memory legality at $\{0, t_*, T\}$, cubic slope concavity at `s_lo_cell` and
  `s_hi_cell` plus `m3(r) + m4(r)*h_dag + m5*h_dag^2 >= 0` at `x_dagger`,
  selector `p`-independence, no-wraparound bounds, all four chord inequalities
  at $n = 98{,}304$, and the 12-decimal and 9-decimal exact `atanh` bounds.
- The written proof (`two-regime-tower.tex` / `two-regime-tower.pdf`)
  establishes the continuous Fubini and Lebesgue operator reduction, compact
  trimming (Lemma 3.3), and the random affine map transfer from $\mathbb{T}^d$
  to integer sets (Section 5).

Zachary J. Lewis is the sole human author. The author credits **Gemini 4 Neon**
(Google) as an AI research assistant for this construction, and credits
**GPT-6.3 Astra** (OpenAI) and **Claude Fable 5.2** (Anthropic) alongside
**Gemini 4 Neon** across the companion Erdos Problem #142 preprint series. AI
tools helped develop the two-regime split-class tower construction, run
adversarial proof audits, prepare the manuscript, and write the exact rational
and Lean 4 checks.
