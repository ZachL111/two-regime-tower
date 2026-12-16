import Init
open Std Lean.Grind

namespace TwoRegimeGeometry

section Algebra
variable {R : Type} [CommRing R]

/-- Generalized pre-marked slope surplus identity (Lemma 3.1, Case 1/2).
    For a pre-marked state of tier `k` and parent class `cls in {0, 1}`
    (`t = 0`, `z = x`, `q_shift = 0`, `b_k = B - 2 * m_k * d_k`,
    `2 * a = B - g`, `2 * u_sigma = (b_k - g) * x - 2 * sigma * d_k`),
    we have identically
    `2 * a * x - (2 * q_shift + 2 * u_sigma) = 2 * d_k * (sigma + m_k * x)`. -/
theorem premarked_surplus_identity
    {B g m_k d_k sigma x : R} :
    let twoA := B - g
    let b_k := B - 2 * m_k * d_k
    let twoQShift : R := 0
    let twoUSigma := (b_k - g) * x - 2 * sigma * d_k
    twoA * x - (twoQShift + twoUSigma) = 2 * d_k * (sigma + m_k * x) := by
  dsimp
  grind

/-- Marked-state slope surplus identity (Lemma 3.1, Case 1/2, `t > 0`,
    either parent class `cls in {0, 1}` and either Regime I or Regime II).
    With `z = x + sigma * t`, `2 * q_shift = -g * sigma * t`,
    `b(t) = B * (1 - 3 * t) - 6 * delta`, `2 * a = B - g`, and
    `2 * u_sigma = (b(t) - g) * x - 2 * sigma * delta`, we have identically
    `2 * a * z - (2 * q_shift + 2 * u_sigma) = (B * t + 2 * delta) * (sigma + 3 * x)`. -/
theorem marked_surplus_identity
    {B g t delta sigma x : R} :
    let twoA := B - g
    let b_t := B * (1 - 3 * t) - 6 * delta
    let z := x + sigma * t
    let twoQShift := -g * sigma * t
    let twoUSigma := (b_t - g) * x - 2 * sigma * delta
    twoA * z - (twoQShift + twoUSigma) = (B * t + 2 * delta) * (sigma + 3 * x) := by
  dsimp
  grind

/-- Generalized linear-x lower-floor memory surplus identity (Section 1 and Lemma 3.1):
    defining `c_eff := c_base + gamma` and `alpha := 2 * m * gamma`, the linear-x
    child memory `h'(x', sigma') = 2 * sigma' * c_eff + alpha * x'` satisfies
    `h'(x', sigma') - 2 * sigma' * c_base = 2 * gamma * (sigma' + m * x')`
    (with `m = 3` on marked states and `m = m_k` on pre-marked tier `k`, for
    both parent classes `cls in {0, 1}`). -/
theorem linear_slope_memory_surplus_identity
    {c_base gamma m sigma' x' : R} :
    let c_eff := c_base + gamma
    let alpha := 2 * m * gamma
    let h' := 2 * sigma' * c_eff + alpha * x'
    h' - 2 * sigma' * c_base = 2 * gamma * (sigma' + m * x') := by
  dsimp
  grind

/-- Exact Case-1 cancellation for three pre-marked children sharing `(k, cls)`
    (same `m_k, d_k`) with `sigma1 + sigma2 + sigma3 = 0` and
    `x1 + x2 + x3 = 0` (Lemma 3.2 and Lemma 3.1, Case 1). -/
theorem premarked_case1_cancellation
    {B g m_k d_k sigma1 sigma2 sigma3 x1 x2 x3 : R}
    (hsig : sigma1 + sigma2 + sigma3 = 0)
    (hx : x1 + x2 + x3 = 0) :
    let b_k := B - 2 * m_k * d_k
    let u1 := (b_k - g) * x1 - 2 * sigma1 * d_k
    let u2 := (b_k - g) * x2 - 2 * sigma2 * d_k
    let u3 := (b_k - g) * x3 - 2 * sigma3 * d_k
    u1 + u2 + u3 = 0 := by
  dsimp
  grind

/-- Exact Case-1 cancellation for three marked children sharing `(t, cls)`
    (same `t, delta`) with `sigma1 + sigma2 + sigma3 = 0` and
    `x1 + x2 + x3 = 0`. -/
theorem marked_case1_cancellation
    {B g t delta sigma1 sigma2 sigma3 x1 x2 x3 : R}
    (hsig : sigma1 + sigma2 + sigma3 = 0)
    (hx : x1 + x2 + x3 = 0) :
    let b_t := B * (1 - 3 * t) - 6 * delta
    let s1 := -g * sigma1 * t + ((b_t - g) * x1 - 2 * sigma1 * delta)
    let s2 := -g * sigma2 * t + ((b_t - g) * x2 - 2 * sigma2 * delta)
    let s3 := -g * sigma3 * t + ((b_t - g) * x3 - 2 * sigma3 * delta)
    s1 + s2 + s3 = 0 := by
  dsimp
  grind

/-- Exact Carry `-1` conservation of `z'` in Lemma 3.2 (scaled by `3` to avoid
    division): on two direct branches (`3 * z'_i = 3 * g * z + 6 * w_i - 1`)
    and one reflected branch (`3 * z'_2 = -6 * g * z + 8 - 12 * w_2`),
    `w_1 + w_3 - 2 * w_2 = -1` implies `3 * (z'_1 + z'_3 + z'_2) = 0`. -/
theorem carry_minus_one_z_sum
    {g z w1 w2 w3 : R}
    (hcarry : w1 + w3 - 2 * w2 = -1) :
    let tz1 := 3 * g * z + 6 * w1 - 1
    let tz3 := 3 * g * z + 6 * w3 - 1
    let tz2 := -6 * g * z + 8 - 12 * w2
    tz1 + tz3 + tz2 = 0 := by
  dsimp
  grind

/-- Exact Case-1 cancellation of split-class linear-x child memory in Lemma 3.2
    and Lemma 3.1: because all three points share the exact same parent state
    `s = (x, t, sigma, h, k, cls)`, they share `1_{non-ord}(s)`, `z_eff`, and
    hence the exact same child type `(t', k', cls')` and `(f_common, alpha)`.
    With `h'_i = sigma'_i * f_common + alpha * x'_i`, `sum sigma'_i = 0`, and
    `sum x'_i = 0`, both `sum h'_i = 0` and `sum (2 * q_shift'_i + h'_i) = 0`
    hold identically. -/
theorem split_class_case1_cancellation
    {g t' f_common alpha sigma1 sigma2 sigma3 x1 x2 x3 : R}
    (hsig : sigma1 + sigma2 + sigma3 = 0)
    (hx : x1 + x2 + x3 = 0) :
    let h1 := sigma1 * f_common + alpha * x1
    let h2 := sigma2 * f_common + alpha * x2
    let h3 := sigma3 * f_common + alpha * x3
    let q1 := -g * sigma1 * t'
    let q2 := -g * sigma2 * t'
    let q3 := -g * sigma3 * t'
    h1 + h2 + h3 = 0 /\ (q1 + h1) + (q2 + h2) + (q3 + h3) = 0 := by
  dsimp
  grind

/-- Lemma 3.3 exact square-defect identity (scaled by `2`):
    with `m = w1 + w3 - 2 * w2`, we have
    `2 * (w1^2 + w3^2 - 2 * w2^2) = (w1 - w3)^2 + 4 * m * w2 + m^2`. -/
theorem square_defect_identity {w1 w2 w3 : R} :
    let m := w1 + w3 - 2 * w2
    2 * (w1 * w1 + w3 * w3 - 2 * w2 * w2) =
      (w1 - w3) * (w1 - w3) + 4 * m * w2 + m * m := by
  dsimp
  grind

/-- Exact degree-5 unified Taylor double-integral identity for the cubic slope
    envelope `M(u) = b0 + b1*u + b2*u^2 + b3*u^3` (Proposition 4.1, scaled by
    `120` to avoid division): writing `M0 = M(A)`, `M1 = M'(A)`, `M2 = M''(A)`,
    `M3 = M''' = 6*b3`, expanding `M(A + tau)` around `A` and integrating twice
    from `0` to `h` yields `60*M0*h^2 + 20*M1*h^3 + 5*M2*h^4 + M3*h^5`, which
    equals `120 * [F(A + h) - F(A) - h*F'(A)]` for the cubic-slope primitive
    `F(u)` with `F''(u) = M(u)`. Valid identically for both `h > 0` and `h < 0`. -/
theorem cubic_taylor_unified_identity
    {b0 b1 b2 b3 A h : R} :
    let M0 := b0 + b1 * A + b2 * A * A + b3 * A * A * A
    let M1 := b1 + 2 * b2 * A + 3 * b3 * A * A
    let M2 := 2 * b2 + 6 * b3 * A
    let M3 := 6 * b3
    let F2 := fun u : R =>
      60 * b0 * u * u + 20 * b1 * u * u * u + 10 * b2 * u * u * u * u + 6 * b3 * u * u * u * u * u
    let F1 := fun u : R =>
      120 * b0 * u + 60 * b1 * u * u + 40 * b2 * u * u * u + 30 * b3 * u * u * u * u
    F2 (A + h) - F2 A - h * F1 A =
      60 * M0 * h * h + 20 * M1 * h * h * h + 5 * M2 * h * h * h * h + M3 * h * h * h * h * h := by
  dsimp
  grind

/-- Exact integral identity for the minimax quadratic `S`-proxy
    `S_proxy(u) = eta0 + eta1*u + eta2*u^2` (Proposition 4.1, scaled by `6`):
    `6 * int_{A}^{A + h} S_proxy(u) du = 6*h*S_proxy(A) + 3*h^2*S'_proxy(A) + 2*eta2*h^3`
    identically for every `h` of either sign. -/
theorem quadratic_sproxy_integral_identity
    {eta0 eta1 eta2 A h : R} :
    let S0 := eta0 + eta1 * A + eta2 * A * A
    let S1 := eta1 + 2 * eta2 * A
    let P := fun u : R => 6 * eta0 * u + 3 * eta1 * u * u + 2 * eta2 * u * u * u
    P (A + h) - P A = 6 * h * S0 + 3 * h * h * S1 + 2 * eta2 * h * h * h := by
  dsimp
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Lemma 3.1 Case 2 nonnegativity of the pre-marked slope surplus for both
    Phase I (`d_k = 0`) and Phase II (`d_k > 0`) and both parent classes
    `cls in {0, 1}` when `sigma = 1` and `1 + m_k * x > 0` (`x > -1 / m_k`),
    with strict positivity on Phase II. -/
theorem premarked_case2_surplus_bounds
    {B g m_k d_k x : R}
    (hd : 0 <= d_k)
    (hx : 0 < 1 + m_k * x) :
    let twoA := B - g
    let b_k := B - 2 * m_k * d_k
    let twoUPlus := (b_k - g) * x - 2 * d_k
    0 <= twoA * x - twoUPlus /\ (0 < d_k -> 0 < twoA * x - twoUPlus) := by
  have hx0 : 0 <= 1 + m_k * x := le_of_lt hx
  have hnonneg : 0 <= d_k * (1 + m_k * x) := OrderedRing.mul_nonneg hd hx0
  dsimp
  constructor
  case left =>
    grind
  case right =>
    intro hdpos
    have hpos : 0 < d_k * (1 + m_k * x) := OrderedRing.mul_pos hdpos hx
    grind

/-- Lemma 3.1 Case 2 strict positivity of the marked slope surplus when
    `sigma = 1`, `B * t + 2 * delta > 0`, and `1 + 3 * x > 0` (`x > -1/3`). -/
theorem marked_case2_strict_positivity
    {B g t delta x : R}
    (hcoef : 0 < B * t + 2 * delta)
    (hx : 0 < 1 + 3 * x) :
    let twoA := B - g
    let b_t := B * (1 - 3 * t) - 6 * delta
    let z := x + t
    let twoQShift := -g * t
    let twoUPlus := (b_t - g) * x - 2 * delta
    0 < twoA * z - (twoQShift + twoUPlus) := by
  have h1 : 0 < (B * t + 2 * delta) * (1 + 3 * x) := OrderedRing.mul_pos hcoef hx
  dsimp
  grind

/-- Lemma 3.1 Case 2 strict positivity of the linear-x lower-floor memory
    surplus on direct children (`sigma' = 1`): whenever `gamma > 0` and
    `1 + m * x' > 0`, `h'(x', +1) = 2 * c_eff + alpha * x' > 2 * c_base`. -/
theorem linear_slope_case2_strict_positivity
    {c_base gamma m x' : R}
    (hgam : 0 < gamma)
    (hx : 0 < 1 + m * x') :
    let c_eff := c_base + gamma
    let alpha := 2 * m * gamma
    2 * c_base < 2 * c_eff + alpha * x' := by
  have h1 : 0 < gamma * (1 + m * x') := OrderedRing.mul_pos hgam hx
  dsimp
  grind

/-- Heterogeneous Lemma 3.1 (H3) assembly across arbitrary mixtures of unmarked,
    Phase-I/II pre-marked (`cls in {0, 1}`), and Regime-I/II marked (`cls in {0, 1}`)
    children: if `z1 + z2 + z3 = 0` and every child has nonnegative surplus
    `2 * a * z_i - s_i >= 0`, then `s1 + s2 + s3 <= 0`. -/
theorem heterogeneous_case2_H3
    {twoA z1 z2 z3 s1 s2 s3 : R}
    (hz : z1 + z2 + z3 = 0)
    (h1 : 0 <= twoA * z1 - s1)
    (h2 : 0 <= twoA * z2 - s2)
    (h3 : 0 <= twoA * z3 - s3) :
    s1 + s2 + s3 <= 0 := by
  have hmul : twoA * z1 + twoA * z2 + twoA * z3 = 0 := by
    have : twoA * (z1 + z2 + z3) = twoA * 0 := congrArg (fun v => twoA * v) hz
    grind
  grind

/-- Unified Lemma 3.1 (H2) memory safety on direct children (`sigma'_i = 1`)
    with parent-class splitting (`cls'_i in {0, 1}`) and exact `-g * t'_i`
    marked budget: from `kappa >= 0`, `x1 + x2 + x3 <= 0`, and termwise
    `-kappa * x_i <= q'_i + h'_i` (established independently per child `i`
    against `x_min^{(cls'_i)}`), we obtain `sum (q'_i + h'_i) >= 0`. -/
theorem memory_safety_case2_H2
    {kappa x1 x2 x3 q1' q2' q3' h1' h2' h3' : R}
    (hkap : 0 <= kappa)
    (hx : x1 + x2 + x3 <= 0)
    (hh1 : -kappa * x1 <= q1' + h1')
    (hh2 : -kappa * x2 <= q2' + h2')
    (hh3 : -kappa * x3 <= q3' + h3') :
    0 <= (q1' + h1') + (q2' + h2') + (q3' + h3') := by
  have hneg : 0 <= -(x1 + x2 + x3) := by grind
  have hm : 0 <= kappa * (-(x1 + x2 + x3)) := OrderedRing.mul_nonneg hkap hneg
  grind

/-- Exact endpoint-minimization theorem for the linear-fractional parent bound
    `(z_thr - 4 * delta(t)) / b(t)` on any affine piece `[ta, tb]` (Regime I
    `[0, t_*]` or Regime II `[t_*, T]`): if `x_lb` is bounded above by the
    endpoint ratio at both `ta` and `tb`, then `b(t) * x_lb <= z_thr - 4 * delta(t)`
    at every interior `t in [ta, tb]`. Consequently, `min_{t in [0, T]} (z_thr - 4*delta(t))/b(t)`
    is attained at the tent vertices `{0, t_*, T}`. -/
theorem linear_fractional_endpoint_min
    {ta tb t z_thr da db d_t ba bb b_t x_lb : R}
    (hdt : 0 < tb - ta)
    (hta : ta <= t)
    (htb : t <= tb)
    (hd : (tb - ta) * d_t = (tb - t) * da + (t - ta) * db)
    (hb : (tb - ta) * b_t = (tb - t) * ba + (t - ta) * bb)
    (hend_a : ba * x_lb <= z_thr - 4 * da)
    (hend_b : bb * x_lb <= z_thr - 4 * db) :
    b_t * x_lb <= z_thr - 4 * d_t := by
  have hwa : 0 <= (tb - t) * ((z_thr - 4 * da) - ba * x_lb) :=
    OrderedRing.mul_nonneg (by grind) (by grind)
  have hwb : 0 <= (t - ta) * ((z_thr - 4 * db) - bb * x_lb) :=
    OrderedRing.mul_nonneg (by grind) (by grind)
  have hmul_b : ((tb - ta) * b_t) * x_lb = ((tb - t) * ba + (t - ta) * bb) * x_lb :=
    congrArg (fun v => v * x_lb) hb
  have hscaled : (tb - ta) * (b_t * x_lb) <= (tb - ta) * (z_thr - 4 * d_t) := by
    grind
  match Classical.em (b_t * x_lb <= z_thr - 4 * d_t) with
  | Or.inl hok => exact hok
  | Or.inr hlt =>
    have hpos : 0 < b_t * x_lb - (z_thr - 4 * d_t) := by grind
    have hcontra : 0 < (tb - ta) * (b_t * x_lb - (z_thr - 4 * d_t)) :=
      OrderedRing.mul_pos hdt hpos
    grind

/-- Exact two-regime piece-by-piece affine endpoint theorem for marked memory
    legality `-g * t + 2 * c_base^{(c)}(t) >= -kappa * (1/2 + t - 4 * dp) / bp`
    on any affine piece `[ta, tb]` (`[0, t_*]` or `[t_*, T]`): if the
    cross-multiplied inequality holds at both endpoints `ta` and `tb`, it holds
    at every real `t in [ta, tb]`. Applying this theorem on Regime I `[0, t_*]`
    and Regime II `[t_*, T]` certifies all real `t in [0, T]` from the three
    tent vertices `{0, t_*, T}`. -/
theorem marked_affine_endpoint_theorem
    {ta tb t g kappa half bp dp cba cbb cb_t : R}
    (hdt : 0 < tb - ta)
    (hta : ta <= t)
    (htb : t <= tb)
    (hcb : (tb - ta) * cb_t = (tb - t) * cba + (t - ta) * cbb)
    (hend_a : -kappa * (half + ta - 4 * dp) <= bp * (-g * ta + 2 * cba))
    (hend_b : -kappa * (half + tb - 4 * dp) <= bp * (-g * tb + 2 * cbb)) :
    -kappa * (half + t - 4 * dp) <= bp * (-g * t + 2 * cb_t) := by
  have hwa : 0 <= (tb - t) * (bp * (-g * ta + 2 * cba) - (-kappa * (half + ta - 4 * dp))) :=
    OrderedRing.mul_nonneg (by grind) (by grind)
  have hwb : 0 <= (t - ta) * (bp * (-g * tb + 2 * cbb) - (-kappa * (half + tb - 4 * dp))) :=
    OrderedRing.mul_nonneg (by grind) (by grind)
  have hmul_bp : bp * ((tb - ta) * cb_t) = bp * ((tb - t) * cba + (t - ta) * cbb) :=
    congrArg (fun v => bp * v) hcb
  have hscaled :
      (tb - ta) * (-kappa * (half + t - 4 * dp)) <= (tb - ta) * (bp * (-g * t + 2 * cb_t)) := by
    grind
  match Classical.em (-kappa * (half + t - 4 * dp) <= bp * (-g * t + 2 * cb_t)) with
  | Or.inl hok => exact hok
  | Or.inr hlt =>
    have hpos : 0 < (-kappa * (half + t - 4 * dp)) - bp * (-g * t + 2 * cb_t) := by grind
    have hcontra : 0 < (tb - ta) * ((-kappa * (half + t - 4 * dp)) - bp * (-g * t + 2 * cb_t)) :=
      OrderedRing.mul_pos hdt hpos
    grind

end Algebra

section ExactTwoRegimeCertificate

/-- Exact natural-number and integer representation of the Two-Regime Split-Class
    Tower at `n = 98,304`, `K = 47` pre-marked tiers (`27` Phase I + `20` Phase II),
    and marked tent transition at `t_* = 7 * T / 24 = 259 / 82,808`. All checks
    run by exact cross-multiplication inside Lean 4's kernel with zero axioms. -/
private def nVal : Nat := 98304
private def j0Val : Nat := 36217
private def j1Val : Nat := 41404
private def piecesVal : Nat := 24
private def tentKVal : Nat := 7
private def stepVal : Nat := 37
private def qVal : Nat := 888
private def jPreStart : Nat := 40464
private def preWidth : Nat := 20
private def KPre : Nat := 47
private def phase1Count : Nat := 27

-- Exact reduced fractions:
-- B = n / (2 * j1) = 12288 / 10351
private def BNum : Nat := 12288
private def BDen : Nat := 10351
-- a = n / (4 * j0) = 24576 / 36217
private def aNum : Nat := 24576
private def aDen : Nat := 36217
-- g = B - 2*a < 0; positive magnitude gAbs = 2*a - B = 63,737,856 / 374,882,167
private def gAbsNum : Nat := 2 * aNum * BDen - BNum * aDen
private def gDen : Nat := BDen * aDen
-- T = q * B / n = 111 / 10351
private def TNum : Nat := 111
private def TDen : Nat := 10351
-- t_* = 7 * T / 24 = 259 / 82808
private def tMidNum : Nat := 259
private def tMidDen : Nat := 82808
-- kappa = 743 / 100000
private def kapNum : Nat := 743
private def kapDen : Nat := 100000
private def ppm : Nat := 1000000

-- Two-regime marked tent vertices in units of 10^-6 (storing |c_eff| since c_eff <= 0):
--   cls = 0 at t = 0:    (d0_0, -ce0_0, a0_0) = (1984, -180, 8303)
--   cls = 1 at t = 0:    (d0_1, -ce0_1, a0_1) = (1984, -178, 8260)
--   shared at t = t_*:   (dm,   -cem,   am)   = (1375, -269, 9370)
--   shared at t = T:     (0,     0,     aT)   = (0,       0,  915)
private def d0_0Ppm : Nat := 1984
private def ce0_0AbsPpm : Nat := 180
private def a0_0Ppm : Nat := 8303

private def d0_1Ppm : Nat := 1984
private def ce0_1AbsPpm : Nat := 178
private def a0_1Ppm : Nat := 8260

private def dmPpm : Nat := 1375
private def cemAbsPpm : Nat := 269
private def amPpm : Nat := 9370

private def aTPpm : Nat := 915

/-- Split-class pre-marked tier record storing `(js, je, d1, |ce1|, al1, d0, |ce0|, al0)`
    in units of `10^-6`, matching `_PRE_RAW` in `verify.py`. -/
private structure PreTier where
  js : Nat
  je : Nat
  d1 : Nat
  ce1Abs : Nat
  al1 : Nat
  d0 : Nat
  ce0Abs : Nat
  al0 : Nat

-- All 47 dual-phase split-class pre-marked tiers (27 Phase I + 20 Phase II):
private def preTiersData : List PreTier := [
  { js := 40464, je := 40484, d1 :=    0, ce1Abs := 1479, al1 :=  231, d0 :=    0, ce0Abs := 1474, al0 :=  319 },
  { js := 40484, je := 40504, d1 :=    0, ce1Abs := 1437, al1 :=  480, d0 :=    0, ce0Abs := 1436, al0 :=  543 },
  { js := 40504, je := 40524, d1 :=    0, ce1Abs := 1392, al1 :=  750, d0 :=    0, ce0Abs := 1392, al0 :=  802 },
  { js := 40524, je := 40544, d1 :=    0, ce1Abs := 1351, al1 :=  991, d0 :=    0, ce0Abs := 1353, al0 := 1035 },
  { js := 40544, je := 40564, d1 :=    0, ce1Abs := 1311, al1 := 1231, d0 :=    0, ce0Abs := 1312, al0 := 1276 },
  { js := 40564, je := 40584, d1 :=    0, ce1Abs := 1271, al1 := 1466, d0 :=    0, ce0Abs := 1272, al0 := 1516 },
  { js := 40584, je := 40604, d1 :=    0, ce1Abs := 1230, al1 := 1711, d0 :=    0, ce0Abs := 1232, al0 := 1755 },
  { js := 40604, je := 40624, d1 :=    0, ce1Abs := 1190, al1 := 1951, d0 :=    0, ce0Abs := 1192, al0 := 1996 },
  { js := 40624, je := 40644, d1 :=    0, ce1Abs := 1150, al1 := 2191, d0 :=    0, ce0Abs := 1152, al0 := 2236 },
  { js := 40644, je := 40664, d1 :=    0, ce1Abs := 1109, al1 := 2432, d0 :=    0, ce0Abs := 1111, al0 := 2476 },
  { js := 40664, je := 40684, d1 :=    0, ce1Abs := 1069, al1 := 2672, d0 :=    0, ce0Abs := 1071, al0 := 2716 },
  { js := 40684, je := 40704, d1 :=    0, ce1Abs := 1033, al1 := 2894, d0 :=    0, ce0Abs := 1031, al0 := 2956 },
  { js := 40704, je := 40724, d1 :=    0, ce1Abs :=  990, al1 := 3152, d0 :=    0, ce0Abs :=  990, al0 := 3204 },
  { js := 40724, je := 40744, d1 :=    0, ce1Abs :=  950, al1 := 3393, d0 :=    0, ce0Abs :=  952, al0 := 3437 },
  { js := 40744, je := 40764, d1 :=    0, ce1Abs :=  910, al1 := 3633, d0 :=    0, ce0Abs :=  912, al0 := 3677 },
  { js := 40764, je := 40784, d1 :=    0, ce1Abs :=  869, al1 := 3878, d0 :=    0, ce0Abs :=  872, al0 := 3917 },
  { js := 40784, je := 40804, d1 :=    0, ce1Abs :=  830, al1 := 4113, d0 :=    0, ce0Abs :=  832, al0 := 4158 },
  { js := 40804, je := 40824, d1 :=    0, ce1Abs :=  791, al1 := 4354, d0 :=    0, ce0Abs :=  793, al0 := 4398 },
  { js := 40824, je := 40844, d1 :=    0, ce1Abs :=  750, al1 := 4599, d0 :=    0, ce0Abs :=  753, al0 := 4638 },
  { js := 40844, je := 40864, d1 :=    0, ce1Abs :=  712, al1 := 4834, d0 :=    0, ce0Abs :=  713, al0 := 4878 },
  { js := 40864, je := 40884, d1 :=    0, ce1Abs :=  672, al1 := 5075, d0 :=    0, ce0Abs :=  674, al0 := 5119 },
  { js := 40884, je := 40904, d1 :=    0, ce1Abs :=  633, al1 := 5315, d0 :=    0, ce0Abs :=  635, al0 := 5359 },
  { js := 40904, je := 40924, d1 :=    0, ce1Abs :=  593, al1 := 5557, d0 :=    0, ce0Abs :=  595, al0 := 5600 },
  { js := 40924, je := 40944, d1 :=    0, ce1Abs :=  554, al1 := 5796, d0 :=    0, ce0Abs :=  556, al0 := 5840 },
  { js := 40944, je := 40964, d1 :=    0, ce1Abs :=  515, al1 := 6036, d0 :=    0, ce0Abs :=  517, al0 := 6080 },
  { js := 40964, je := 40984, d1 :=    0, ce1Abs :=  475, al1 := 6276, d0 :=    0, ce0Abs :=  477, al0 := 6320 },
  { js := 40984, je := 41004, d1 :=    0, ce1Abs :=  436, al1 := 6517, d0 :=    0, ce0Abs :=  438, al0 := 6561 },
  { js := 41004, je := 41024, d1 :=   96, ce1Abs :=  423, al1 := 6605, d0 :=   96, ce0Abs :=  425, al0 := 6650 },
  { js := 41024, je := 41044, d1 :=  195, ce1Abs :=  410, al1 := 6690, d0 :=  194, ce0Abs :=  412, al0 := 6734 },
  { js := 41044, je := 41064, d1 :=  293, ce1Abs :=  397, al1 := 6775, d0 :=  292, ce0Abs :=  399, al0 := 6819 },
  { js := 41064, je := 41084, d1 :=  391, ce1Abs :=  385, al1 := 6860, d0 :=  390, ce0Abs :=  387, al0 := 6904 },
  { js := 41084, je := 41104, d1 :=  489, ce1Abs :=  372, al1 := 6944, d0 :=  488, ce0Abs :=  374, al0 := 6989 },
  { js := 41104, je := 41124, d1 :=  586, ce1Abs :=  359, al1 := 7029, d0 :=  586, ce0Abs :=  361, al0 := 7074 },
  { js := 41124, je := 41144, d1 :=  684, ce1Abs :=  347, al1 := 7114, d0 :=  683, ce0Abs :=  349, al0 := 7158 },
  { js := 41144, je := 41164, d1 :=  781, ce1Abs :=  334, al1 := 7199, d0 :=  781, ce0Abs :=  336, al0 := 7243 },
  { js := 41164, je := 41184, d1 :=  878, ce1Abs :=  321, al1 := 7284, d0 :=  878, ce0Abs :=  323, al0 := 7328 },
  { js := 41184, je := 41204, d1 :=  975, ce1Abs :=  309, al1 := 7368, d0 :=  975, ce0Abs :=  311, al0 := 7412 },
  { js := 41204, je := 41224, d1 := 1072, ce1Abs :=  296, al1 := 7453, d0 := 1072, ce0Abs :=  298, al0 := 7497 },
  { js := 41224, je := 41244, d1 := 1169, ce1Abs :=  284, al1 := 7538, d0 := 1168, ce0Abs :=  285, al0 := 7582 },
  { js := 41244, je := 41264, d1 := 1265, ce1Abs :=  271, al1 := 7622, d0 := 1265, ce0Abs :=  273, al0 := 7666 },
  { js := 41264, je := 41284, d1 := 1362, ce1Abs :=  259, al1 := 7707, d0 := 1361, ce0Abs :=  261, al0 := 7751 },
  { js := 41284, je := 41304, d1 := 1458, ce1Abs :=  246, al1 := 7792, d0 := 1458, ce0Abs :=  248, al0 := 7836 },
  { js := 41304, je := 41324, d1 := 1554, ce1Abs :=  234, al1 := 7876, d0 := 1554, ce0Abs :=  236, al0 := 7920 },
  { js := 41324, je := 41344, d1 := 1650, ce1Abs :=  221, al1 := 7961, d0 := 1649, ce0Abs :=  223, al0 := 8005 },
  { js := 41344, je := 41364, d1 := 1746, ce1Abs :=  209, al1 := 8045, d0 := 1745, ce0Abs :=  211, al0 := 8089 },
  { js := 41364, je := 41384, d1 := 1841, ce1Abs :=  196, al1 := 8130, d0 := 1841, ce0Abs :=  198, al0 := 8174 },
  { js := 41384, je := 41404, d1 := 1937, ce1Abs :=  184, al1 := 8214, d0 := 1936, ce0Abs :=  186, al0 := 8258 }
]

private structure QPair where
  num : Nat
  den : Nat

private def mkQ (n d : Nat) : QPair :=
  { num := n, den := d }

private def qPairLt (x y : QPair) : Bool :=
  x.num * y.den < y.num * x.den

private def qPairLe (x y : QPair) : Bool :=
  x.num * y.den <= y.num * x.den

private structure ParentClass where
  bpNum : Nat
  bpDen : Nat
  dpPpm : Nat

-- Exact marked slopes b(0), b(t_*), b(T):
private def b0_0Q : QPair :=
  mkQ (BNum * ppm - 6 * d0_0Ppm * BDen) (BDen * ppm)

private def b0_1Q : QPair :=
  mkQ (BNum * ppm - 6 * d0_1Ppm * BDen) (BDen * ppm)

private def bMidQ : QPair :=
  mkQ (BNum * (tMidDen - 3 * tMidNum) * ppm - 6 * dmPpm * BDen * tMidDen) (BDen * tMidDen * ppm)

private def bTQ : QPair :=
  mkQ (BNum * (TDen - 3 * TNum)) (BDen * TDen)

-- Exact b_k = B - 2 * m_k * d_k for a pre-marked tier
private def tierBkQ (js dkPpm : Nat) : QPair :=
  let mkNum := 6 * j1Val
  let mkDen := 5 * j1Val - 3 * js
  mkQ (BNum * mkDen * ppm - 2 * mkNum * dkPpm * BDen) (BDen * mkDen * ppm)

-- Parent classes for cls = 0 (strictly unmarked parents: P_0 = {(B, 0)})
private def parentClasses0 : List ParentClass :=
  [{ bpNum := BNum, bpDen := BDen, dpPpm := 0 }]

-- Parent classes for cls = 1 (all 99 classes in P_1: unmarked + 4 marked vertices + 94 pre-marked tier-class pairs)
private def parentClasses1 : List ParentClass :=
  let base : List ParentClass := [
    { bpNum := BNum,     bpDen := BDen,     dpPpm := 0 },
    { bpNum := b0_0Q.num, bpDen := b0_0Q.den, dpPpm := d0_0Ppm },
    { bpNum := b0_1Q.num, bpDen := b0_1Q.den, dpPpm := d0_1Ppm },
    { bpNum := bMidQ.num, bpDen := bMidQ.den, dpPpm := dmPpm },
    { bpNum := bTQ.num,   bpDen := bTQ.den,   dpPpm := 0 }
  ]
  let tierCls1 : List ParentClass := preTiersData.map (fun t =>
    let bq := tierBkQ t.js t.d1
    { bpNum := bq.num, bpDen := bq.den, dpPpm := t.d1 })
  let tierCls0 : List ParentClass := preTiersData.map (fun t =>
    let bq := tierBkQ t.js t.d0
    { bpNum := bq.num, bpDen := bq.den, dpPpm := t.d0 })
  base ++ tierCls1 ++ tierCls0

-- Evaluate x_par_lb = (zNum/zDen - 4*dp/ppm) / (bpNum/bpDen) for one parent class
private def xParLbOf (zNum zDen : Nat) (pc : ParentClass) : QPair :=
  let lhs := zNum * ppm
  let rhs := 4 * pc.dpPpm * zDen
  mkQ ((lhs - rhs) * pc.bpDen) (zDen * ppm * pc.bpNum)

-- Marked t = 0 parent class (b^(0)(0), d0_0) which attains the minimum in P_1
private def markT0Parent : ParentClass :=
  { bpNum := b0_0Q.num, bpDen := b0_0Q.den, dpPpm := d0_0Ppm }

private def unmParent : ParentClass :=
  { bpNum := BNum, bpDen := BDen, dpPpm := 0 }

-- Helper proving exact strict floor improvement x_min^(1)(z) < x_min^(0)(z)
-- by certifying that some class in P_1 (specifically markT0Parent) is strictly
-- below x_min^(0)(z) = z / B AND attains the minimum over all 99 classes in P_1:
private def checkStrictFloorAt (zNum zDen : Nat) : Bool :=
  let xm0 := xParLbOf zNum zDen unmParent
  let xm1 := xParLbOf zNum zDen markT0Parent
  qPairLt xm1 xm0 &&
  parentClasses1.all (fun pc => qPairLe xm1 (xParLbOf zNum zDen pc))

private def checkSplitClassFloor : Bool :=
  parentClasses0.length == 1 &&
  parentClasses1.length == 2 * KPre + 5 &&
  checkStrictFloorAt 1 2 &&
  checkStrictFloorAt (tMidDen + 2 * tMidNum) (2 * tMidDen) &&
  checkStrictFloorAt (TDen + 2 * TNum) (2 * TDen) &&
  preTiersData.all (fun t => checkStrictFloorAt t.js (2 * j1Val)) &&
  -- Active split witness at t = 0:
  -- 2 * |c_base^(0)(0)| = (6*ce0_0Abs + a0_0) / (3*ppm) satisfies
  -- kappa * x_min^(1)(1/2) < 2 * |c_base^(0)(0)| <= kappa * x_min^(0)(1/2)
  let cb0_0TwoAbs := mkQ (6 * ce0_0AbsPpm + a0_0Ppm) (3 * ppm)
  let xm0 := xParLbOf 1 2 unmParent
  let xm1 := xParLbOf 1 2 markT0Parent
  (kapNum * xm1.num * cb0_0TwoAbs.den < cb0_0TwoAbs.num * kapDen * xm1.den) &&
  (cb0_0TwoAbs.num * kapDen * xm0.den <= kapNum * xm0.num * cb0_0TwoAbs.den)

/-- Exact kernel-checked verification of two-regime tent vertex consistency:
    exact `B, a, T, t_* = 7*T/24 = 259/82,808` (exact knot `tent_k = 7` of `24`),
    `b(T) < b(t_*) < b^{(0)}(0) = b^{(1)}(0) < B < 6/5`, strictly decreasing
    `b'(t) < 0` on both Regime I `[0, t_*]` and Regime II `[t_*, T]`, rising
    Regime-I slopes `a0_0, a0_1 < am` and deepening offsets `|ce0_0|, |ce0_1| < |cem|`,
    descending Regime-II slopes `aT < am`, and `g + alpha < -3/20` at all vertices. -/
theorem two_regime_tent_vertex_consistency :
    BNum * (2 * j1Val) = nVal * BDen /\
    aNum * (4 * j0Val) = nVal * aDen /\
    TNum * (2 * j1Val) = qVal * TDen /\
    qVal = piecesVal * stepVal /\
    0 < tentKVal /\ tentKVal < piecesVal /\
    tMidNum * (piecesVal * TDen) = tentKVal * TNum * tMidDen /\
    BNum * aDen < 2 * aNum * BDen /\
    -- Exact marked slope ordering 113/100 < b(T) < b(t_*) < b(0) < B < 6/5
    3 * tMidNum < tMidDen /\
    3 * TNum < TDen /\
    113 * bTQ.den < 100 * bTQ.num /\
    qPairLt bTQ bMidQ = true /\
    qPairLt bMidQ b0_0Q = true /\
    b0_0Q.num = b0_1Q.num /\ b0_0Q.den = b0_1Q.den /\
    qPairLt b0_0Q { num := BNum, den := BDen } = true /\
    5 * BNum < 6 * BDen /\
    -- b'(t) < 0 on Regime I [0, t_*]: 6 * (d0 - dm) / t_* < 3 * B
    d0_0Ppm > dmPpm /\ d0_1Ppm > dmPpm /\
    6 * (d0_0Ppm - dmPpm) * BDen * tMidDen < 3 * BNum * ppm * tMidNum /\
    -- b'(t) < 0 on Regime II [t_*, T]: 6 * dm / (T - t_*) < 3 * B
    -- Note T - t_* = (17/24) * T = (17 * TNum) / (24 * TDen)
    6 * dmPpm * BDen * (24 * TDen) < 3 * BNum * ppm * (17 * TNum) /\
    -- Two-regime tent shape: Regime I rises to peak at t_*, Regime II descends to T
    a0_1Ppm < a0_0Ppm /\ a0_0Ppm < amPpm /\ aTPpm < amPpm /\
    ce0_1AbsPpm < ce0_0AbsPpm /\ ce0_0AbsPpm < cemAbsPpm /\
    -- g + alpha < -3/20 at peak am (hence at all 4 vertices)
    20 * amPpm < ppm /\
    amPpm * gDen < gAbsNum * ppm /\
    20 * (gAbsNum * ppm - amPpm * gDen) > 3 * gDen * ppm := by
  decide

/-- Exact kernel-checked verification that parent-class splitting (`cls in {0, 1}`)
    yields a strict improvement in the parent lower floor `x_min^{(0)}(z) > x_min^{(1)}(z)`
    at `z = 1/2`, `z = 1/2 + t_*`, `z = 1/2 + T`, and every pre-marked tier threshold
    `z_1, ..., z_47`, AND that splitting is genuinely active at `t = 0`:
    `cls = 0` satisfies its own `(H2)` floor `-kappa * x_min^{(0)}(1/2) <= 2 * c_base^{(0)}(0)`
    while strictly beating the unsplit `cls = 1` floor `2 * c_base^{(0)}(0) < -kappa * x_min^{(1)}(1/2)`. -/
theorem split_class_floor_strict_improvement :
    checkSplitClassFloor = true := by
  decide

-- Exact check of one pre-marked tier for one parent class cls in {0, 1}
private def checkOneTierClass (idx : Nat) (t : PreTier) (cls : Nat) : Bool :=
  let twoJ1 := 2 * j1Val
  let fiveJ1 := 5 * j1Val
  let sixJ1 := 6 * j1Val
  let dkPpm := if cls == 1 then t.d1 else t.d0
  let cekAbsPpm := if cls == 1 then t.ce1Abs else t.ce0Abs
  let alkPpm := if cls == 1 then t.al1 else t.al0
  let okPart : Bool :=
    t.js == jPreStart + preWidth * idx &&
    t.je == t.js + preWidth &&
    3 * t.js < fiveJ1 && 3 * t.je < fiveJ1 &&
    (if idx < phase1Count then dkPpm == 0 else dkPpm > 0)
  let mkNum := sixJ1
  let mkDen := fiveJ1 - 3 * t.js
  let mk1Num := sixJ1
  let mk1Den := fiveJ1 - 3 * t.je
  let bkPosLhs := BNum * mkDen * ppm
  let bkPosRhs := 2 * mkNum * dkPpm * BDen
  let bkQ := tierBkQ t.js dkPpm
  let okRanges : Bool :=
    bkPosRhs < bkPosLhs &&
    28 * mkDen < 10 * mkNum && mkNum < 3 * mkDen &&
    32 * dkPpm < ppm &&
    0 < alkPpm && 20 * alkPpm < ppm &&
    alkPpm * gDen < gAbsNum * ppm &&
    20 * (gAbsNum * ppm - alkPpm * gDen) > 3 * gDen * ppm &&
    113 * bkQ.den < 100 * bkQ.num && bkQ.num * BDen <= BNum * bkQ.den
  -- c_base_k^(cls) = -(cekAbs + alk / (2 * mk))
  let cbkAbs := mkQ (2 * cekAbsPpm * mkNum + alkPpm * mkDen) (2 * ppm * mkNum)
  -- Split-class H2 legality across ALL parent classes in P_cls:
  let pcs := if cls == 0 then parentClasses0 else parentClasses1
  let okMem : Bool :=
    pcs.all (fun pc =>
      let z4Lhs := t.js * ppm
      let z4Rhs := 4 * pc.dpPpm * twoJ1
      let numX := (z4Lhs - z4Rhs) * pc.bpDen
      let denX := twoJ1 * ppm * pc.bpNum
      z4Rhs < z4Lhs &&
      5 * numX > 2 * denX &&
      2 * cbkAbs.num * kapDen * denX <= kapNum * numX * cbkAbs.den)
  -- Lemma 3.3 height gap for both sig = +1 and sig = -2:
  let okGap : Bool :=
    10 * (4 * cekAbsPpm + alkPpm) < 4 * ppm &&
    10 * alkPpm < 4 * ppm + 80 * cekAbsPpm
  -- Plateau reachability x_top(k, cls, sig) < u_top_min(k, sig):
  let topBase := TDen * ppm + 2 * TNum * ppm
  let topDen := 2 * TDen * ppm
  let topPosNum := topBase + 4 * dkPpm * TDen
  let topNegRhs := 8 * dkPpm * TDen
  let topNegNum := topBase - topNegRhs
  let okTopPos : Bool :=
    mkDen < mkNum && topPosNum * bkQ.den * mkNum < (mkNum - mkDen) * topDen * bkQ.num
  let okTopNeg : Bool :=
    topNegRhs < topBase && topNegNum * bkQ.den * mk1Num < 2 * mk1Den * topDen * bkQ.num
  -- x_pre1(k, cls, sig) = (z_1 + 2*sig*d_k) / b_k <= 1/2:
  let pre1Base := jPreStart * ppm
  let pre1Den := twoJ1 * ppm
  let pre1PosNum := pre1Base + 2 * dkPpm * twoJ1
  let pre1NegRhs := 4 * dkPpm * twoJ1
  let pre1NegNum := pre1Base - pre1NegRhs
  let okPre1 : Bool :=
    2 * pre1PosNum * bkQ.den <= pre1Den * bkQ.num &&
    pre1NegRhs < pre1Base &&
    2 * pre1NegNum * bkQ.den <= pre1Den * bkQ.num
  -- Exact child upper-domain bounds A(u_lo) + 1 < 5/6 and A(-1/3) + 1 < 5/6:
  let gkAbs := mkQ (gAbsNum * ppm - alkPpm * gDen) (gDen * ppm)
  let okDom : Bool :=
    2 * mk1Den < mk1Num &&
    6 * gkAbs.num * mkDen * ppm < (ppm + 12 * cekAbsPpm) * gkAbs.den * mkNum &&
    2 * gkAbs.num * ppm < (ppm + 12 * cekAbsPpm) * gkAbs.den &&
    6 * (gkAbs.num * (mk1Num - 2 * mk1Den) * ppm + 4 * cekAbsPpm * gkAbs.den * mk1Num)
      < gkAbs.den * mk1Num * ppm &&
    2 * gkAbs.num * ppm + 24 * cekAbsPpm * gkAbs.den < gkAbs.den * ppm
  okPart && okRanges && okMem && okGap && okTopPos && okTopNeg && okPre1 && okDom

private def checkAll47TiersSplit : Bool :=
  preTiersData.length == KPre &&
  (preTiersData.zip (List.range KPre)).all (fun (t, idx) =>
    checkOneTierClass idx t 0 && checkOneTierClass idx t 1)

/-- Exact kernel-checked verification of all 47 dual-phase split-class pre-marked
    tiers (`27` Phase I with `d_k = 0`, `20` Phase II with `d_k > 0`) for BOTH
    `cls = 0` (against `P_0`) and `cls = 1` (against all 99 parent classes in `P_1`):
    contiguous partition of `[40464, 41404]`, parameter ranges, split-class `(H2)`
    memory legality, Lemma 3.3 height gap, plateau reachability, `x_pre1 <= 1/2`,
    and child upper-domain bounds. -/
theorem all_47_tiers_split_class_memory_and_geometry : checkAll47TiersSplit = true := by
  decide

-- Exact check of marked memory legality -g*t + 2*c_base^(c)(t) >= -kappa*(1/2 + t - 4*dp)/bp
-- at all three tent vertices t in {0, t_*, T} for BOTH cls = 0 (P_0) and cls = 1 (all 99 classes in P_1)!
private def checkMarkedVertex (tNum tDen ceAbsPpm alPpm : Nat) (pcs : List ParentClass) : Bool :=
  -- LHS = gAbs * (tNum / tDen) - (6*ceAbs + al) / (3*ppm)
  let posNum := 3 * ppm * gAbsNum * tNum
  let negNum := (6 * ceAbsPpm + alPpm) * gDen * tDen
  let lhsDen := 3 * ppm * gDen * tDen
  -- z_m = 1/2 + tNum/tDen = (tDen + 2*tNum) / (2*tDen)
  let zNum := tDen + 2 * tNum
  let zDen := 2 * tDen
  pcs.all (fun pc =>
    let z4Lhs := zNum * ppm
    let z4Rhs := 4 * pc.dpPpm * zDen
    let numX := (z4Lhs - z4Rhs) * pc.bpDen
    let denX := zDen * ppm * pc.bpNum
    let okX : Bool := z4Rhs < z4Lhs && 5 * numX > 2 * denX
    -- Need LHS >= -kappa * (numX / denX)
    -- If posNum >= negNum then LHS >= 0 >= -kappa * x automatically;
    -- otherwise LHS = -(negNum - posNum)/lhsDen >= -kappa * (numX/denX)
    -- <=> (negNum - posNum) * kapDen * denX <= kapNum * numX * lhsDen.
    let okH2 : Bool :=
      if posNum >= negNum then true
      else (negNum - posNum) * kapDen * denX <= kapNum * numX * lhsDen
    okX && okH2)

private def checkMarkedMemoryAll : Bool :=
  -- cls = 0 at t = 0, t_*, T against P_0
  checkMarkedVertex 0 1 ce0_0AbsPpm a0_0Ppm parentClasses0 &&
  checkMarkedVertex tMidNum tMidDen cemAbsPpm amPpm parentClasses0 &&
  checkMarkedVertex TNum TDen 0 aTPpm parentClasses0 &&
  -- cls = 1 at t = 0, t_*, T against ALL 99 classes in P_1
  checkMarkedVertex 0 1 ce0_1AbsPpm a0_1Ppm parentClasses1 &&
  checkMarkedVertex tMidNum tMidDen cemAbsPpm amPpm parentClasses1 &&
  checkMarkedVertex TNum TDen 0 aTPpm parentClasses1

/-- Exact kernel-checked verification of two-regime split-class marked memory
    legality `-g * t + 2 * c_base^{(c)}(t) >= -kappa * x_min^{(c)}(1/2 + t)`
    at all three tent vertices `t in {0, t_*, T}` across `P_0` (`cls = 0`) and
    all 99 parent classes in `P_1` (`cls = 1`), which by
    `marked_affine_endpoint_theorem` certifies every real `t in [0, T]`. -/
theorem marked_memory_two_regime_split_class : checkMarkedMemoryAll = true := by
  decide

-- Exact signed rational checks for cubic slope envelope M(u) and x_dagger cubic dominance!
-- Using exact Int arithmetic so polynomial signs are checked verbatim without sign flips.
private def nInt : Int := 98304
private def j0Int : Int := 36217
private def j1Int : Int := 41404
private def BIntNum : Int := 12288
private def BIntDen : Int := 10351
private def gIntNum : Int := -63737856
private def gIntDen : Int := 374882167
private def kapIntNum : Int := 743
private def kapIntDen : Int := 100000

-- Cubic concave slope envelope M(u) = (b0 + b1*u + b2*u^2 + b3*u^3) / 100000
private def b0Sl : Int := 108931
private def b1Sl : Int := -42756
private def b2Sl : Int := -205154
private def b3Sl : Int := -16990

-- Minimax quadratic S-proxy S_proxy(u) = (eta0 + eta1*u + eta2*u^2) / 1000000
private def eta1Int : Int := -146711
private def eta2Int : Int := 8579

-- Exact grid indices of [A_lo, A_hi] on [-1/2, 5/6] at n = 98,304:
-- s_lo_cell = -1/2 + 9495/98304 = -13219 / 32768
-- s_hi_cell = -1/2 + 25472/98304 = -185 / 768
private def iLoCell : Int := 9495
private def iHiCell : Int := 25472

private def checkCubicEnvelopeAndXDagger : Bool :=
  -- 1. Verify exact bracketing of A_lo = g*r - 1/3 - kappa by s_lo_cell = -1/2 + iLoCell/n
  --    A_lo = (3*kapIntDen*gIntNum*j0Int - gIntDen*nInt*kapIntDen - 3*kapIntNum*gIntDen*nInt)
  --           / (3*gIntDen*nInt*kapIntDen)
  let aLoNum : Int :=
    3 * kapIntDen * gIntNum * j0Int - gIntDen * nInt * kapIntDen - 3 * kapIntNum * gIntDen * nInt
  let aLoDen : Int := 3 * gIntDen * nInt * kapIntDen
  let sLoNum : Int := 2 * iLoCell - nInt
  let sLoDen : Int := 2 * nInt
  let okSLo : Bool :=
    sLoNum * aLoDen <= aLoNum * sLoDen &&
    aLoNum * sLoDen < (sLoNum + 2) * aLoDen
  -- 2. Verify exact bracketing of A_hi = g*(-1/2) - 1/3 + kappa by s_hi_cell = -1/2 + iHiCell/n
  --    A_hi = (-3*kapIntDen*gIntNum - 2*gIntDen*kapIntDen + 6*kapIntNum*gIntDen)
  --           / (6*gIntDen*kapIntDen)
  let aHiNum : Int :=
    -3 * kapIntDen * gIntNum - 2 * gIntDen * kapIntDen + 6 * kapIntNum * gIntDen
  let aHiDen : Int := 6 * gIntDen * kapIntDen
  let sHiNum : Int := 2 * iHiCell - nInt
  let sHiDen : Int := 2 * nInt
  let okSHi : Bool :=
    (sHiNum - 2) * aHiDen < aHiNum * sHiDen &&
    aHiNum * sHiDen <= sHiNum * aHiDen
  -- 3. Strict concavity M''(u) < 0 at BOTH endpoints s_lo_cell and s_hi_cell, plus b3 <= 0
  --    100000 * M''(p/q) = (2*b2*q + 6*b3*p) / q
  let okConcavLo : Bool := 2 * b2Sl * sLoDen + 6 * b3Sl * sLoNum < 0
  let okConcavHi : Bool := 2 * b2Sl * sHiDen + 6 * b3Sl * sHiNum < 0
  let okB3 : Bool := b3Sl <= 0
  -- 4. Strict positivity M'(s_hi_cell) > 0 (which with M'' < 0 gives M' > 0 on [s_lo_cell, s_hi_cell])
  --    100000 * M'(p/q) = (b1*q^2 + 2*b2*p*q + 3*b3*p^2) / q^2
  let okDerivHi : Bool :=
    b1Sl * sHiDen * sHiDen + 2 * b2Sl * sHiNum * sHiDen + 3 * b3Sl * sHiNum * sHiNum > 0
  -- 5. Quadratic S-proxy monotonicity: S'_proxy(A_hi) < 0 and eta2 >= 0
  --    1000000 * S'_proxy(aHiNum/aHiDen) = (eta1*aHiDen + 2*eta2*aHiNum) / aHiDen
  let okSProxy : Bool :=
    eta2Int >= 0 && eta1Int * aHiDen + 2 * eta2Int * aHiNum < 0
  -- 6. Exact x_dagger cubic dominance: m3(r) + m4(r)*h_dag + m5*h_dag^2 >= 0!
  --    Since m3(r) = M'(A_r)/(12*lam), m4(r) = M''(A_r)/(48*lam), m5 = b3/(40*lam),
  --    multiplying by 240*lam > 0 gives:
  --      20 * M'(A_r) + 5 * M''(A_r) * h_dag + 6 * b3 * h_dag^2 >= 0.
  --    Exact A_r = g*r - 1/3 = (3*gIntNum*j0Int - gIntDen*nInt) / (3*gIntDen*nInt)
  let arNum : Int := 3 * gIntNum * j0Int - gIntDen * nInt
  let arDen : Int := 3 * gIntDen * nInt
  --    Exact x_dag = (2/3 - r) / (2*B) = ((2*nInt - 3*j0Int) * BIntDen) / (6*nInt*BIntNum)
  --    Exact h_dag = 2*kappa*x_dag = (kapIntNum * (2*nInt - 3*j0Int) * BIntDen) / (3*kapIntDen*nInt*BIntNum)
  let hdNum : Int := kapIntNum * (2 * nInt - 3 * j0Int) * BIntDen
  let hdDen : Int := 3 * kapIntDen * nInt * BIntNum
  --    Scaled derivatives at A_r (multiplied by 100000 * arDen^2):
  let m1ArScaled : Int := b1Sl * arDen * arDen + 2 * b2Sl * arNum * arDen + 3 * b3Sl * arNum * arNum
  let m2ArScaled : Int := (2 * b2Sl * arDen + 6 * b3Sl * arNum) * arDen
  let b3Scaled : Int := b3Sl * arDen * arDen
  let okM3Pos : Bool := m1ArScaled > 0
  let okM4Neg : Bool := m2ArScaled < 0
  let okHDagPos : Bool := hdNum > 0
  --    Exact scaled sum (multiplied by 100000 * 240 * lam * arDen^2 * hdDen^2 > 0):
  let domScaled : Int :=
    20 * m1ArScaled * hdDen * hdDen
    + 5 * m2ArScaled * hdNum * hdDen
    + 6 * b3Scaled * hdNum * hdNum
  let okDom : Bool := domScaled >= 0
  okSLo && okSHi && okConcavLo && okConcavHi && okB3 && okDerivHi && okSProxy &&
    okM3Pos && okM4Neg && okHDagPos && okDom

/-- Exact kernel-checked verification of the cubic concave slope envelope `M(u)`
    at both checked grid cell endpoints `s_lo_cell = -13219/32768 <= A_lo` and
    `s_hi_cell = -185/768 >= A_hi` (`M''(s_lo_cell) < 0`, `M''(s_hi_cell) < 0`,
    `b3 <= 0`, `M'(s_hi_cell) > 0`), minimax quadratic `S`-proxy monotonicity
    (`S'_proxy(A_hi) < 0`, `eta2 >= 0`), and exact cubic dominance
    `m3(r) + m4(r) * h_dag + m5 * h_dag^2 >= 0` at `x_dagger = (2/3 - r)/(2*B)`. -/
theorem cubic_slope_envelope_and_xdagger_dominance :
    checkCubicEnvelopeAndXDagger = true := by
  decide

-- Exact check of selector p-independence on z_eff >= z_1 for unmarked (cls = 0)
-- and ALL 99 parent classes in P_1 (cls = 1):
private def checkSelectorSplit : Bool :=
  let twoJ1 := 2 * j1Val
  let alphaMaxPpm := amPpm       -- 9370 / 10^6 is the global maximum across all vertices & 47 tiers
  let maxAbsCePpm := 1479        -- tier 1 cls=1 is the global maximum |c_eff|
  let okMaxAl : Bool :=
    preTiersData.all (fun t => t.al0 <= alphaMaxPpm && t.al1 <= alphaMaxPpm) &&
    a0_0Ppm <= alphaMaxPpm && a0_1Ppm <= alphaMaxPpm && aTPpm <= alphaMaxPpm
  let okMaxCe : Bool :=
    preTiersData.all (fun t => t.ce0Abs <= maxAbsCePpm && t.ce1Abs <= maxAbsCePpm) &&
    ce0_0AbsPpm <= maxAbsCePpm && ce0_1AbsPpm <= maxAbsCePpm && cemAbsPpm <= maxAbsCePpm
  let gEffMin := mkQ (gAbsNum * ppm - alphaMaxPpm * gDen) (gDen * ppm)
  -- Unmarked parents: z_1 + gAbs * x_min^(0)(z_1) > 1/2 + kappa
  let xm0_1 := xParLbOf jPreStart twoJ1 unmParent
  let okUnm : Bool :=
    2 * jPreStart * gDen * xm0_1.den * kapDen + 2 * gAbsNum * xm0_1.num * twoJ1 * kapDen >
      twoJ1 * gDen * xm0_1.den * (kapDen + 2 * kapNum)
  -- Marked/pre-marked parents (all 99 classes in P_1):
  -- z_1 + (gAbs - alpha_max) * x_par_lb > 1/2 + 4 * max_abs_ce
  let okPM : Bool :=
    parentClasses1.all (fun pc =>
      let z4Lhs := jPreStart * ppm
      let z4Rhs := 4 * pc.dpPpm * twoJ1
      let x1 := mkQ ((z4Lhs - z4Rhs) * pc.bpDen) (twoJ1 * ppm * pc.bpNum)
      z4Rhs < z4Lhs && 5 * x1.num > 2 * x1.den &&
      2 * jPreStart * gEffMin.den * x1.den * ppm + 2 * gEffMin.num * x1.num * twoJ1 * ppm >
        twoJ1 * gEffMin.den * x1.den * (ppm + 8 * maxAbsCePpm))
  okMaxAl && okMaxCe && alphaMaxPpm * gDen < gAbsNum * ppm && okUnm && okPM

/-- Exact kernel-checked verification of split-class selector `p`-independence on
    `z_eff >= z_1` (unmarked `P_0` and all 99 classes in `P_1`), Lemma 3.3
    no-wraparound `w in (-1/10, 9/10)` across both branches of `p`, all tent
    vertices `{0, t_*, T}`, and both `sigma in {+1, -2}`, and all four exact
    two-region chord inequalities at `n = 98,304`, `Lambda - lambda = 8.2e-11`,
    `Lip_neg < 995/1000`, `Lip_pos < 7/2`, and `W_ord >= 79/500`. -/
theorem selector_nowrap_and_chord_geometry :
    checkSelectorSplit = true /\
    -- Lemma 3.3 no-wraparound upper bound w < 9/10 on BOTH branches of p:
    --   min-branch: 3/4 + (T + (5/6)*gAbs)/2 + gAbs*T < 9/10
    20 * (6 * TNum * gDen + 5 * gAbsNum * TDen + 12 * gAbsNum * TNum) < 36 * TDen * gDen /\
    --   p_min-branch (unmarked kappa/2 and marked/pre-marked 2*1479/10^6 + (5/12)*9370/10^6):
    20 * (kapNum * gDen * TDen + 2 * kapDen * gAbsNum * TNum) < 6 * kapDen * gDen * TDen /\
    20 * ((24 * 1479 + 5 * amPpm) * gDen * TDen + 12 * ppm * gAbsNum * TNum)
      < 36 * ppm * gDen * TDen /\
    -- Lemma 3.3 lower bound w > -1/10 across unmarked and marked vertices {0, t_*, T} for sig in {+1, -2}:
    10 * kapNum < 2 * kapDen /\
    10 * (6 * ce0_0AbsPpm + a0_0Ppm) < 6 * ppm /\
    10 * (6 * ce0_1AbsPpm + a0_1Ppm) < 6 * ppm /\
    10 * (6 * cemAbsPpm + amPpm) < 6 * ppm /\
    10 * (6 * gAbsNum * tMidNum * ppm + amPpm * gDen * tMidDen) < 6 * ppm * gDen * tMidDen /\
    10 * aTPpm < 6 * ppm /\
    10 * (6 * gAbsNum * TNum * ppm + aTPpm * gDen * TDen) < 6 * ppm * gDen * TDen /\
    -- Jump-cell derivative jump cap: B * (1/2000000) / 2 < 1/1000000 <=> B < 4
    BNum < 4 * BDen /\
    -- Four exact two-region chord-allowance inequalities at n = 98,304,
    -- Lambda - lambda = 82 / 10^12, Lip_neg < 995/1000, Lip_pos < 7/2, jump <= 10^{-6}:
    let gapNum : Nat := 82
    let gapDen : Nat := 1000000000000
    -- 1. Smooth x <= 0: (995/1000)/(8*n^2) <= (79/500) * gap
    995 * 500 * gapDen <= 1000 * 8 * nVal * nVal * 79 * gapNum /\
    -- 2. Smooth x >= 0: (7/2)/(8*n^2) <= (3/5) * gap
    7 * 5 * gapDen <= 2 * 8 * nVal * nVal * 3 * gapNum /\
    -- 3. Jump cells x_{U,k}: (995/1000)/(8*n^2) + 1/(4*10^6*n) <= (2/5) * gap
    --    LHS = (995 * 1000 + 2 * nVal) / (8000000 * nVal^2)
    (995 * 1000 + 2 * nVal) * 5 * gapDen <= 8000000 * nVal * nVal * 2 * gapNum /\
    -- 4. Jump cells x_{E,k}, x_dagger: (7/2)/(8*n^2) + 1/(4*10^6*n) <= (3/4) * gap
    --    LHS = (7 * 1000000 + 4 * nVal) / (16 * 1000000 * nVal^2)
    (7 * 1000000 + 4 * nVal) * 4 * gapDen <= 16 * nVal * nVal * 1000000 * 3 * gapNum := by
  decide

end ExactTwoRegimeCertificate

end TwoRegimeGeometry

#print axioms TwoRegimeGeometry.premarked_surplus_identity
#print axioms TwoRegimeGeometry.marked_surplus_identity
#print axioms TwoRegimeGeometry.linear_slope_memory_surplus_identity
#print axioms TwoRegimeGeometry.premarked_case1_cancellation
#print axioms TwoRegimeGeometry.marked_case1_cancellation
#print axioms TwoRegimeGeometry.carry_minus_one_z_sum
#print axioms TwoRegimeGeometry.split_class_case1_cancellation
#print axioms TwoRegimeGeometry.square_defect_identity
#print axioms TwoRegimeGeometry.cubic_taylor_unified_identity
#print axioms TwoRegimeGeometry.quadratic_sproxy_integral_identity
#print axioms TwoRegimeGeometry.premarked_case2_surplus_bounds
#print axioms TwoRegimeGeometry.marked_case2_strict_positivity
#print axioms TwoRegimeGeometry.linear_slope_case2_strict_positivity
#print axioms TwoRegimeGeometry.heterogeneous_case2_H3
#print axioms TwoRegimeGeometry.memory_safety_case2_H2
#print axioms TwoRegimeGeometry.linear_fractional_endpoint_min
#print axioms TwoRegimeGeometry.marked_affine_endpoint_theorem
#print axioms TwoRegimeGeometry.two_regime_tent_vertex_consistency
#print axioms TwoRegimeGeometry.split_class_floor_strict_improvement
#print axioms TwoRegimeGeometry.all_47_tiers_split_class_memory_and_geometry
#print axioms TwoRegimeGeometry.marked_memory_two_regime_split_class
#print axioms TwoRegimeGeometry.cubic_slope_envelope_and_xdagger_dominance
#print axioms TwoRegimeGeometry.selector_nowrap_and_chord_geometry
