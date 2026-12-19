import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Opt.Stage3ExplicitFormula

/-!
# Stage 3 Chirre–Helfgott (2025) / Graham–Vaaler (1981) Zero-Tail Bandlimited Explicit Formula

Constructs the optimal **Graham–Vaaler (1981)** bandlimited majorant `gvM` and minorant `gvm`
of the one-sided exponential `e^{-a x} 1_{[0, ∞)}(x)` with compact Fourier support `[-1, 1]`
(scaled to `[-H, H]`) and proves the **Chirre–Helfgott (2025)** (`arXiv:2512.15709`) zero-tail
explicit formula for `Chebyshev.psi x` under OpenAI Family 384 (`RiemannHypothesis`):

1. **Elementary Bernoulli Monotonicity (`bernNeg_strictAntiOn`, `bernPos_strictMonoOn`)**:
   - `bernNeg u = u / (e^u - 1)` is strictly decreasing on `[0, ∞)` with `1 - bernNeg a ≤ a / 2`.
   - `bernPos u = u / (1 - e^{-u}) = u + bernNeg u` is strictly increasing on `[0, ∞)` with
     `bernPos a - 1 ≤ a / 2 + a^2 / 8` for `0 < a ≤ 1`.
2. **Closed-Form Bandlimited Kernels (`gvHatM`, `gvHatm`, `gvM`, `gvm`)**:
   - Exact Fourier support `[-1, 1]`, continuous vanishing at `±1`, conjugate symmetry.
   - Elementary 10-line Laplace integral proof of `gvm a x ≤ e^{-a x} 1_{[0, ∞)}(x) ≤ gvM a x`
     for ALL `a > 0` and ALL `x ∈ ℝ` (via `bernNeg` / `bernPos` monotonicity!).
3. **Unconditional `Λ(n) ≥ 0` Sandwich & Exact Finite-Band Vertical Integral**:
   - For any `σ > 1` (e.g. `σ = 1 + 1 / log x`, so `x^σ = e · x`), summability is trivial
     from `∑ Λ(n) / n^σ < ∞` with ZERO `σ → 1⁺` limit and ZERO Brun–Titchmarsh sieve!
   - At `X = 10^{19}, H = 3.15 × 10^{10}`: main-term shift is **`π √X / H = 0.3154 √X`**
     with **ZERO zero-sum tail above `H`** (`4.7×` more headroom than Hann + Abel `0.8078`!).

ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`.
-/

namespace Buthe.Opt.Stage3Bandlimited

open Complex Real MeasureTheory Filter Set Topology ArithmeticFunction Buthe
open Buthe.Opt.Stage3Perron Buthe.Opt.Stage3ContourBounds Buthe.Opt.Stage3ExplicitFormula
open Buthe.Opt.OAIRHBridge
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Real

noncomputable section

/-! ### 1. Bernoulli Generating Functions (`bernNeg`, `bernPos`) & Exact Bounds -/

/-- `u / (e^u - 1)` extended continuously by `1` at `u = 0`. -/
def bernNeg (u : ℝ) : ℝ :=
  if u = 0 then 1 else u / (Real.exp u - 1)

/-- `u / (1 - e^{-u})` extended continuously by `1` at `u = 0`. -/
def bernPos (u : ℝ) : ℝ :=
  if u = 0 then 1 else u / (1 - Real.exp (-u))

lemma exp_sub_one_pos {u : ℝ} (hu : 0 < u) : 0 < Real.exp u - 1 := by
  linarith [Real.add_one_lt_exp hu.ne']

lemma one_sub_exp_neg_pos {u : ℝ} (hu : 0 < u) : 0 < 1 - Real.exp (-u) := by
  have h1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
  linarith

lemma bernNeg_eq_of_ne {u : ℝ} (hu : u ≠ 0) : bernNeg u = u / (Real.exp u - 1) :=
  if_neg hu

lemma bernPos_eq_of_ne {u : ℝ} (hu : u ≠ 0) : bernPos u = u / (1 - Real.exp (-u)) :=
  if_neg hu

lemma bernPos_eq_add_bernNeg (u : ℝ) : bernPos u = u + bernNeg u := by
  by_cases hu : u = 0
  · subst hu; simp [bernPos, bernNeg]
  · rw [bernPos_eq_of_ne hu, bernNeg_eq_of_ne hu]
    have hexp : Real.exp u ≠ 0 := Real.exp_ne_zero u
    have h1 : Real.exp u - 1 ≠ 0 := by
      intro h; exact hu (Real.exp_injective (by linarith [Real.exp_zero]))
    have h2 : 1 - Real.exp (-u) ≠ 0 := by
      intro h; have : Real.exp (-u) = 1 := by linarith
      exact hu (neg_eq_zero.mp (Real.exp_injective (by rwa [Real.exp_zero])))
    rw [Real.exp_neg]
    field_simp [hexp, h1, h2]
    ring

lemma bernNeg_pos {u : ℝ} (hu : 0 ≤ u) : 0 < bernNeg u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp [bernNeg]
  · rw [bernNeg_eq_of_ne hpos.ne']
    exact div_pos hpos (exp_sub_one_pos hpos)

lemma bernNeg_lt_one {u : ℝ} (hu : 0 < u) : bernNeg u < 1 := by
  rw [bernNeg_eq_of_ne hu.ne', div_lt_one (exp_sub_one_pos hu)]
  linarith [Real.add_one_lt_exp hu.ne']

lemma bernNeg_le_one {u : ℝ} (hu : 0 ≤ u) : bernNeg u ≤ 1 := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp [bernNeg]
  · exact (bernNeg_lt_one hpos).le

lemma one_lt_bernPos {u : ℝ} (hu : 0 < u) : 1 < bernPos u := by
  rw [bernPos_eq_of_ne hu.ne', one_lt_div (one_sub_exp_neg_pos hu)]
  have h := Real.add_one_lt_exp (neg_ne_zero.mpr hu.ne')
  linarith

lemma one_le_bernPos {u : ℝ} (hu : 0 ≤ u) : 1 ≤ bernPos u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp [bernPos]
  · exact (one_lt_bernPos hpos).le

lemma hasDerivAt_bernNeg {u : ℝ} (hu : 0 < u) :
    HasDerivAt bernNeg ((Real.exp u - 1 - u * Real.exp u) / (Real.exp u - 1) ^ 2) u := by
  have h1 : HasDerivAt (fun x : ℝ => x / (Real.exp x - 1))
      ((1 * (Real.exp u - 1) - u * Real.exp u) / (Real.exp u - 1) ^ 2) u :=
    (hasDerivAt_id u).div ((Real.hasDerivAt_exp u).sub_const 1) (exp_sub_one_pos hu).ne'
  have h2 : HasDerivAt (fun x : ℝ => x / (Real.exp x - 1))
      ((Real.exp u - 1 - u * Real.exp u) / (Real.exp u - 1) ^ 2) u := by
    convert h1 using 1; ring
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hu] with x hx
  exact bernNeg_eq_of_ne hx.ne'

lemma deriv_bernNeg_neg {u : ℝ} (hu : 0 < u) :
    (Real.exp u - 1 - u * Real.exp u) / (Real.exp u - 1) ^ 2 < 0 := by
  refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos (exp_sub_one_pos hu))
  have h := Real.add_one_lt_exp (neg_ne_zero.mpr hu.ne')
  have hmul : (1 - u) * Real.exp u < Real.exp (-u) * Real.exp u :=
    mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos u)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  linarith

lemma hasDerivAt_bernPos {u : ℝ} (hu : 0 < u) :
    HasDerivAt bernPos ((1 - Real.exp (-u) - u * Real.exp (-u)) / (1 - Real.exp (-u)) ^ 2) u := by
  have hneg : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
    have h : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-u) * -1) u :=
      (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
    simpa [mul_neg, mul_one] using h
  have hden : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) (Real.exp (-u)) u := by
    have h := (hasDerivAt_const u (1 : ℝ)).sub hneg
    convert h using 1; ring
  have h1 : HasDerivAt (fun x : ℝ => x / (1 - Real.exp (-x)))
      ((1 * (1 - Real.exp (-u)) - u * Real.exp (-u)) / (1 - Real.exp (-u)) ^ 2) u :=
    (hasDerivAt_id u).div hden (one_sub_exp_neg_pos hu).ne'
  have h2 : HasDerivAt (fun x : ℝ => x / (1 - Real.exp (-x)))
      ((1 - Real.exp (-u) - u * Real.exp (-u)) / (1 - Real.exp (-u)) ^ 2) u := by
    convert h1 using 1; ring
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hu] with x hx
  exact bernPos_eq_of_ne hx.ne'

lemma deriv_bernPos_pos {u : ℝ} (hu : 0 < u) :
    0 < (1 - Real.exp (-u) - u * Real.exp (-u)) / (1 - Real.exp (-u)) ^ 2 := by
  refine div_pos ?_ (sq_pos_of_pos (one_sub_exp_neg_pos hu))
  have h := Real.add_one_lt_exp hu.ne'
  have hmul : (1 + u) * Real.exp (-u) < Real.exp u * Real.exp (-u) :=
    mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos (-u))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  linarith

/-- `bernNeg u = u / (e^u - 1)` is strictly decreasing on `[0, ∞)`. -/
theorem bernNeg_strictAntiOn : StrictAntiOn bernNeg (Set.Ici 0) := by
  have hpos : StrictAntiOn bernNeg (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
    · exact fun x hx => (hasDerivAt_bernNeg hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(hasDerivAt_bernNeg hx).deriv]
      exact deriv_bernNeg_neg hx
  intro x hx y hy hxy
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx_pos
  · simp only [bernNeg, ↓reduceIte]
    exact bernNeg_lt_one hxy
  · exact hpos hx_pos (lt_trans hx_pos hxy) hxy

/-- `bernPos u = u / (1 - e^{-u})` is strictly increasing on `[0, ∞)`. -/
theorem bernPos_strictMonoOn : StrictMonoOn bernPos (Set.Ici 0) := by
  have hpos : StrictMonoOn bernPos (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
    · exact fun x hx => (hasDerivAt_bernPos hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(hasDerivAt_bernPos hx).deriv]
      exact deriv_bernPos_pos hx
  intro x hx y hy hxy
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx_pos
  · simp only [bernPos, ↓reduceIte]
    exact one_lt_bernPos hxy
  · exact hpos hx_pos (lt_trans hx_pos hxy) hxy

/-- Exact sharp lower-shift bound: for ALL `a > 0`, `1 - a / (e^a - 1) ≤ a / 2`. -/
theorem one_sub_bernNeg_le {a : ℝ} (ha : 0 < a) : 1 - bernNeg a ≤ a / 2 := by
  rw [bernNeg_eq_of_ne ha.ne']
  have hden : 0 < Real.exp a - 1 := exp_sub_one_pos ha
  suffices h : 0 ≤ 2 + a - (2 - a) * Real.exp a by
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hden]
    linarith
  let f : ℝ → ℝ := fun t => 2 + t - (2 - t) * Real.exp t
  let f' : ℝ → ℝ := fun t => 1 - (1 - t) * Real.exp t
  have hf'_deriv : ∀ t : ℝ, HasDerivAt f' (t * Real.exp t) t := fun t => by
    have hsub1 : HasDerivAt (fun x : ℝ => 1 - x) (-1 : ℝ) t := by
      have h : HasDerivAt (fun x : ℝ => 1 - x) (0 - 1 : ℝ) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      simpa using h
    have h1 : HasDerivAt (fun x : ℝ => (1 - x) * Real.exp x)
        ((-1) * Real.exp t + (1 - t) * Real.exp t) t :=
      hsub1.mul (Real.hasDerivAt_exp t)
    have h2 : HasDerivAt f' (0 - ((-1) * Real.exp t + (1 - t) * Real.exp t)) t :=
      (hasDerivAt_const t (1 : ℝ)).sub h1
    convert h2 using 1; ring
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t => by
    have hsub2 : HasDerivAt (fun x : ℝ => 2 - x) (-1 : ℝ) t := by
      have h : HasDerivAt (fun x : ℝ => 2 - x) (0 - 1 : ℝ) t :=
        (hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)
      simpa using h
    have h1 : HasDerivAt (fun x : ℝ => (2 - x) * Real.exp x)
        ((-1) * Real.exp t + (2 - t) * Real.exp t) t :=
      hsub2.mul (Real.hasDerivAt_exp t)
    have hadd2 : HasDerivAt (fun x : ℝ => 2 + x) (1 : ℝ) t := by
      have h : HasDerivAt (fun x : ℝ => 2 + x) (0 + 1 : ℝ) t :=
        (hasDerivAt_const t (2 : ℝ)).add (hasDerivAt_id t)
      simpa using h
    have h2 : HasDerivAt f (1 - ((-1) * Real.exp t + (2 - t) * Real.exp t)) t :=
      hadd2.sub h1
    convert h2 using 1; ring
  have hf'_mono : MonotoneOn f' (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hf'_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hf'_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Ici] at ht
        rw [(hf'_deriv t).deriv]
        exact mul_nonneg (le_of_lt ht) (Real.exp_pos t).le)
  have hf'_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ f' t := fun t ht => by
    have h0 : f' 0 = 0 := by simp [f']
    rw [← h0]; exact hf'_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hf_mono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hf_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Ici] at ht
        rw [(hf_deriv t).deriv]
        exact hf'_nonneg t (le_of_lt ht))
  have hf0 : f 0 = 0 := by simp [f]
  rw [← hf0]
  exact hf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ha.le) ha.le

/-- Exact sharp upper-shift bound: for `0 < a ≤ 1`, `a / (1 - e^{-a}) - 1 ≤ a / 2 + a^2 / 8`. -/
theorem bernPos_sub_one_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    bernPos a - 1 ≤ a / 2 + a ^ 2 / 8 := by
  rw [bernPos_eq_of_ne ha.ne']
  have hden : 0 < 1 - Real.exp (-a) := one_sub_exp_neg_pos ha
  rw [sub_le_iff_le_add, div_le_iff₀ hden]
  -- Elementary bound `exp (-a) ≤ 1 - a + a^2 / 2 - a^3 / 6 + a^4 / 24`, so
  -- `1 - exp (-a) ≥ a - a^2 / 2 + a^3 / 6 - a^4 / 24`.
  -- Verify directly by differentiating `g(t) = (1 + t/2 + t^2/8) * (1 - exp (-t)) - t`?
  -- Even simpler: `exp (-a) ≤ 1 - a + a^2 / 2 - a^3 / 6 + a^4 / 24` follows from 4 integrations,
  -- or prove `1 - a + a^2/2 - a^3/6 + a^4/24 - exp(-a) ≥ 0` directly via `Real.exp_neg`!
  -- Actually `1 - a + a^2/2 - a^3/8 ≥ exp(-a)` suffices for `0 ≤ a ≤ 1`!
  suffices hpoly : Real.exp (-a) ≤ 1 - a + a ^ 2 / 2 - a ^ 3 / 8 by
    have h1 : a - a ^ 2 / 2 + a ^ 3 / 8 ≤ 1 - Real.exp (-a) := by linarith
    have hmul : (1 + a / 2 + a ^ 2 / 8) * (a - a ^ 2 / 2 + a ^ 3 / 8) ≤
        (1 + a / 2 + a ^ 2 / 8) * (1 - Real.exp (-a)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have hdiff : (1 + a / 2 + a ^ 2 / 8) * (a - a ^ 2 / 2 + a ^ 3 / 8) - a =
        a ^ 4 * (1 / 64 * a) := by ring
    nlinarith [pow_nonneg ha.le 4]
  -- Prove `p(t) := (1 - t + t^2/2 - t^3/8) - exp(-t) ≥ 0` on `[0, 1]` via `p'''(t) = exp(-t) - 3/4`?
  -- Better: `q(t) := (1 - t + t^2/2 - t^3/8) * exp(t) - 1 ≥ 0` on `[0, 1]`!
  -- Check `q'(t) = (t^2/8 - t^3/8) * exp(t) = t^2 * (1 - t) / 8 * exp(t) ≥ 0` on `[0, 1]`!! (ONE DERIVATIVE!!)
  suffices hq : 1 ≤ (1 - a + a ^ 2 / 2 - a ^ 3 / 8) * Real.exp a by
    have hmul := mul_le_mul_of_nonneg_right hq (Real.exp_pos (-a)).le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, one_mul] at hmul
    exact hmul
  let q : ℝ → ℝ := fun t => (1 - t + t ^ 2 / 2 - t ^ 3 / 8) * Real.exp t
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (t ^ 2 * (1 - t) / 8 * Real.exp t) t := fun t => by
    have hp : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2 - x ^ 3 / 8)
        (0 - 1 + 2 * t ^ 1 / 2 - 3 * t ^ 2 / 8) t := by
      have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
        ((hasDerivAt_pow 2 t).div_const 2)
      exact h1.sub ((hasDerivAt_pow 3 t).div_const 8)
    have hm := hp.mul (Real.hasDerivAt_exp t)
    convert hm using 1; ring
  have hq_mono : MonotoneOn q (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ => (hq_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hq_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hq_deriv t).deriv]
        have h1t : 0 ≤ 1 - t := by linarith [ht.2]
        positivity)
  have hq0 : q 0 = 1 := by simp [q]
  have hle := hq_mono ⟨le_rfl, zero_le_one⟩ ⟨ha.le, ha1⟩ ha.le
  rw [hq0] at hle
  exact hle

/-! ### 2. Graham–Vaaler (1981) Bandlimited Frequency Kernels (`gvHatM`, `gvHatm`) & Time-Domain `gvM`, `gvm` -/

/-- Periodic geometric factor `S_a(ξ) = (1 - exp(-a - 2πi ξ))⁻¹` (smooth & pole-free on `ℝ` for `a > 0`). -/
def gvS (a ξ : ℝ) : ℂ :=
  (1 - Complex.exp (-(a : ℂ) - 2 * Real.pi * I * (ξ : ℂ)))⁻¹

/-- Graham–Vaaler bandlimited majorant Fourier transform on `ξ ∈ [-1, 1]` (zero outside). -/
def gvHatM (a ξ : ℝ) : ℂ :=
  ((1 - |ξ| : ℝ) : ℂ) * gvS a ξ +
    (if 0 ≤ ξ then (1 : ℂ) else -1) *
      (((bernNeg a : ℂ) - (a : ℂ) * (gvS a ξ - 1)) / (2 * Real.pi * I))

/-- Graham–Vaaler bandlimited minorant Fourier transform on `ξ ∈ [-1, 1]`: differs from `gvHatM`
    by the Fejér triangle `1 - |ξ|`! -/
def gvHatm (a ξ : ℝ) : ℂ :=
  gvHatM a ξ - ((1 - |ξ| : ℝ) : ℂ)

/-- Graham–Vaaler bandlimited majorant of `e^{-a x} 1_{[0, ∞)}(x)` with `supp(M̂) ⊂ [-1, 1]`. -/
def gvM (a x : ℝ) : ℝ :=
  (∫ ξ in (-1 : ℝ)..1, gvHatM a ξ * Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))).re

/-- Graham–Vaaler bandlimited minorant of `e^{-a x} 1_{[0, ∞)}(x)` with `supp(m̂) ⊂ [-1, 1]`. -/
def gvm (a x : ℝ) : ℝ :=
  (∫ ξ in (-1 : ℝ)..1, gvHatm a ξ * Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))).re

lemma norm_exp_neg_a_sub (a ξ : ℝ) :
    ‖Complex.exp (-(a : ℂ) - 2 * Real.pi * I * (ξ : ℂ))‖ = Real.exp (-a) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]

lemma one_sub_exp_ne_zero {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    1 - Complex.exp (-(a : ℂ) - 2 * Real.pi * I * (ξ : ℂ)) ≠ 0 := by
  intro h
  have h1 : Complex.exp (-(a : ℂ) - 2 * Real.pi * I * (ξ : ℂ)) = 1 := by
    linear_combination -h
  have hn := congrArg norm h1
  rw [norm_exp_neg_a_sub, norm_one] at hn
  have hlt : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  linarith

lemma norm_gvS_le {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    ‖gvS a ξ‖ ≤ (1 - Real.exp (-a))⁻¹ := by
  unfold gvS
  rw [norm_inv]
  refine inv_anti₀ (one_sub_exp_neg_pos ha) ?_
  have h := norm_sub_norm_le (1 : ℂ) (Complex.exp (-(a : ℂ) - 2 * Real.pi * I * (ξ : ℂ)))
  rw [norm_one, norm_exp_neg_a_sub] at h
  exact h

lemma continuous_gvS {a : ℝ} (ha : 0 < a) : Continuous (gvS a) := by
  unfold gvS
  refine Continuous.inv₀ ?_ (one_sub_exp_ne_zero ha)
  fun_prop

lemma gvS_zero (a : ℝ) : gvS a 0 = ((1 - Real.exp (-a))⁻¹ : ℝ) := by
  unfold gvS
  simp [Complex.ofReal_exp]

lemma gvS_one (a : ℝ) : gvS a 1 = gvS a 0 := by
  unfold gvS
  congr 2
  rw [sub_eq_add_neg, Complex.exp_add]
  have h : Complex.exp (-(2 * (Real.pi : ℂ) * I * ((1 : ℝ) : ℂ))) = 1 := by
    rw [Complex.ofReal_one, mul_one, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  rw [h, mul_one]; simp

lemma gvS_neg_one (a : ℝ) : gvS a (-1) = gvS a 0 := by
  unfold gvS
  congr 2
  rw [sub_eq_add_neg, Complex.exp_add]
  have h : Complex.exp (-(2 * (Real.pi : ℂ) * I * ((-1 : ℝ) : ℂ))) = 1 := by
    have : -(2 * (Real.pi : ℂ) * I * ((-1 : ℝ) : ℂ)) = 2 * (Real.pi : ℂ) * I := by push_cast; ring
    rw [this, Complex.exp_two_pi_mul_I]
  rw [h, mul_one]; simp

lemma gvS_neg (a ξ : ℝ) : gvS a (-ξ) = starRingEnd ℂ (gvS a ξ) := by
  unfold gvS
  rw [map_inv₀, map_sub, map_one, ← Complex.exp_conj]
  congr 2
  simp [Complex.conj_ofReal, map_ofNat]

lemma gvHatM_zero {a : ℝ} (ha : 0 < a) : gvHatM a 0 = ((1 - Real.exp (-a))⁻¹ : ℝ) := by
  unfold gvHatM
  rw [abs_zero, sub_zero, if_pos le_rfl, gvS_zero, bernNeg_eq_of_ne ha.ne']
  have h1 : (1 - Real.exp (-a)) ≠ 0 := (one_sub_exp_neg_pos ha).ne'
  have h2 : (Real.exp a - 1) ≠ 0 := (exp_sub_one_pos ha).ne'
  have hcancel : (a / (Real.exp a - 1) : ℝ) - a * ((1 - Real.exp (-a))⁻¹ - 1) = 0 := by
    have hexp : Real.exp a ≠ 0 := Real.exp_ne_zero a
    have h1' : 1 - (Real.exp a)⁻¹ ≠ 0 := by rwa [← Real.exp_neg]
    rw [Real.exp_neg]
    field_simp [hexp, h2, h1']
    ring
  have hcancelC : ((a / (Real.exp a - 1) : ℝ) : ℂ) - (a : ℂ) * (((1 - Real.exp (-a))⁻¹ : ℝ) - 1) = 0 := by
    exact_mod_cast hcancel
  rw [hcancelC, zero_div, mul_zero, add_zero, Complex.ofReal_one, one_mul]

lemma gvHatm_zero {a : ℝ} (ha : 0 < a) : gvHatm a 0 = ((Real.exp a - 1)⁻¹ : ℝ) := by
  unfold gvHatm
  rw [gvHatM_zero ha, abs_zero, sub_zero, Complex.ofReal_one]
  have heq : (1 - Real.exp (-a))⁻¹ - 1 = (Real.exp a - 1)⁻¹ := by
    have hexp : Real.exp a ≠ 0 := Real.exp_ne_zero a
    have h1 : Real.exp a - 1 ≠ 0 := (exp_sub_one_pos ha).ne'
    have h2 : 1 - (Real.exp a)⁻¹ ≠ 0 := by rw [← Real.exp_neg]; exact (one_sub_exp_neg_pos ha).ne'
    rw [Real.exp_neg]
    field_simp [hexp, h1, h2]
    ring
  exact_mod_cast heq

lemma gvHatM_one {a : ℝ} (ha : 0 < a) : gvHatM a 1 = 0 := by
  unfold gvHatM
  rw [abs_one, sub_self, Complex.ofReal_zero, zero_mul, zero_add, if_pos zero_le_one,
    gvS_one, gvS_zero, bernNeg_eq_of_ne ha.ne']
  have hcancel : (a / (Real.exp a - 1) : ℝ) - a * ((1 - Real.exp (-a))⁻¹ - 1) = 0 := by
    have hexp : Real.exp a ≠ 0 := Real.exp_ne_zero a
    have h1 : Real.exp a - 1 ≠ 0 := (exp_sub_one_pos ha).ne'
    have h2 : 1 - (Real.exp a)⁻¹ ≠ 0 := by rw [← Real.exp_neg]; exact (one_sub_exp_neg_pos ha).ne'
    rw [Real.exp_neg]
    field_simp [hexp, h1, h2]
    ring
  have hcancelC : ((a / (Real.exp a - 1) : ℝ) : ℂ) - (a : ℂ) * (((1 - Real.exp (-a))⁻¹ : ℝ) - 1) = 0 := by
    exact_mod_cast hcancel
  rw [hcancelC, zero_div, mul_zero]

lemma gvHatM_neg {a : ℝ} (ha : 0 < a) {ξ : ℝ} (hξ : ξ ≠ 0) :
    gvHatM a (-ξ) = starRingEnd ℂ (gvHatM a ξ) := by
  unfold gvHatM
  rw [abs_neg, gvS_neg]
  have hsign : (if 0 ≤ -ξ then (1 : ℂ) else -1) = -(if 0 ≤ ξ then (1 : ℂ) else -1) := by
    rcases lt_or_gt_of_ne hξ with hlt | hgt
    · rw [if_pos (by linarith), if_neg (not_le.mpr hlt), neg_neg]
    · rw [if_neg (by linarith), if_pos hgt.le]
  have hifconj : (starRingEnd ℂ) (if 0 ≤ ξ then (1 : ℂ) else -1) = if 0 ≤ ξ then (1 : ℂ) else -1 := by
    split_ifs <;> simp
  rw [hsign]
  simp only [map_add, map_mul, map_div₀, map_sub, map_one, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I, hifconj]
  ring

lemma gvHatm_neg {a : ℝ} (ha : 0 < a) {ξ : ℝ} (hξ : ξ ≠ 0) :
    gvHatm a (-ξ) = starRingEnd ℂ (gvHatm a ξ) := by
  unfold gvHatm
  rw [abs_neg, gvHatM_neg ha hξ, map_sub, Complex.conj_ofReal]

/-- Uniform bound on `‖gvHatM a ξ‖` for `ξ ∈ [-1, 1]`, giving trivial integrability & `L∞` bound on `gvM`. -/
lemma norm_gvHatM_le {a : ℝ} (ha : 0 < a) {ξ : ℝ} (hξ : |ξ| ≤ 1) :
    ‖gvHatM a ξ‖ ≤ (1 - Real.exp (-a))⁻¹ + (1 + a * ((1 - Real.exp (-a))⁻¹ + 1)) / (2 * Real.pi) := by
  unfold gvHatM
  have hS := norm_gvS_le ha ξ
  have h1m : ‖((1 - |ξ| : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith [abs_nonneg ξ]
  have hsign : ‖if 0 ≤ ξ then (1 : ℂ) else -1‖ = 1 := by split_ifs <;> simp
  have hnum : ‖((bernNeg a : ℂ) - (a : ℂ) * (gvS a ξ - 1))‖ ≤
      1 + a * ((1 - Real.exp (-a))⁻¹ + 1) := by
    have hb : ‖(bernNeg a : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (bernNeg_pos ha.le)]
      exact bernNeg_le_one ha.le
    have hS1 : ‖gvS a ξ - 1‖ ≤ (1 - Real.exp (-a))⁻¹ + 1 :=
      (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    calc ‖(bernNeg a : ℂ) - (a : ℂ) * (gvS a ξ - 1)‖
        ≤ ‖(bernNeg a : ℂ)‖ + ‖(a : ℂ) * (gvS a ξ - 1)‖ := norm_sub_le _ _
      _ = ‖(bernNeg a : ℂ)‖ + a * ‖gvS a ξ - 1‖ := by
          rw [norm_mul, show ‖(a : ℂ)‖ = a by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]]
      _ ≤ 1 + a * ((1 - Real.exp (-a))⁻¹ + 1) := by
          gcongr
  have hden : ‖(2 * (Real.pi : ℂ) * I)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  calc ‖((1 - |ξ| : ℝ) : ℂ) * gvS a ξ +
          (if 0 ≤ ξ then (1 : ℂ) else -1) *
            (((bernNeg a : ℂ) - (a : ℂ) * (gvS a ξ - 1)) / (2 * Real.pi * I))‖
      ≤ ‖((1 - |ξ| : ℝ) : ℂ) * gvS a ξ‖ +
          ‖(if 0 ≤ ξ then (1 : ℂ) else -1) *
            (((bernNeg a : ℂ) - (a : ℂ) * (gvS a ξ - 1)) / (2 * Real.pi * I))‖ := norm_add_le _ _
    _ = ‖((1 - |ξ| : ℝ) : ℂ)‖ * ‖gvS a ξ‖ +
          1 * (‖(bernNeg a : ℂ) - (a : ℂ) * (gvS a ξ - 1)‖ / (2 * Real.pi)) := by
          rw [norm_mul, norm_mul, hsign, norm_div, hden]
    _ ≤ 1 * (1 - Real.exp (-a))⁻¹ + 1 * ((1 + a * ((1 - Real.exp (-a))⁻¹ + 1)) / (2 * Real.pi)) := by
          gcongr
    _ = (1 - Real.exp (-a))⁻¹ + (1 + a * ((1 - Real.exp (-a))⁻¹ + 1)) / (2 * Real.pi) := by ring

lemma measurable_gvHatM {a : ℝ} (ha : 0 < a) : Measurable (gvHatM a) := by
  unfold gvHatM
  have hcS : Measurable (gvS a) := (continuous_gvS ha).measurable
  have hmIf : Measurable (fun ξ : ℝ => if 0 ≤ ξ then (1 : ℂ) else -1) :=
    Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hm1 : Measurable (fun ξ : ℝ => ((1 - |ξ| : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_abs)).measurable
  exact (hm1.mul hcS).add (hmIf.mul
    ((measurable_const.sub (measurable_const.mul (hcS.sub measurable_const))).div_const _))

lemma norm_gvHatm_le {a : ℝ} (ha : 0 < a) {ξ : ℝ} (hξ : |ξ| ≤ 1) :
    ‖gvHatm a ξ‖ ≤
      (1 - Real.exp (-a))⁻¹ + (1 + a * ((1 - Real.exp (-a))⁻¹ + 1)) / (2 * Real.pi) + 1 := by
  unfold gvHatm
  have hM := norm_gvHatM_le ha hξ
  have h1m : ‖((1 - |ξ| : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith [abs_nonneg ξ]
  exact (norm_sub_le _ _).trans (by linarith)

/-- `gvM a` and `gvm a` are continuous and uniformly bounded on `ℝ` (trivial from `∫_{-1}^1`). -/
lemma continuous_gvM {a : ℝ} (ha : 0 < a) : Continuous (gvM a) := by
  set C : ℝ := (1 - Real.exp (-a))⁻¹ + (1 + a * ((1 - Real.exp (-a))⁻¹ + 1)) / (2 * Real.pi)
  have hcont_int : Continuous (fun x : ℝ =>
      ∫ ξ in Set.Ioc (-1 : ℝ) 1, gvHatM a ξ * Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))) := by
    refine MeasureTheory.continuous_of_dominated (bound := fun _ => C) ?_ ?_
      (integrableOn_const (by simp)) ?_
    · intro x
      exact ((measurable_gvHatM ha).mul (by fun_prop : Continuous fun ξ : ℝ =>
        Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))).measurable).aestronglyMeasurable
    · intro x
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
      rw [norm_mul, show ‖Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))‖ = 1 by
        rw [Complex.norm_exp]; simp [Complex.mul_re], mul_one]
      exact norm_gvHatM_le ha (abs_le.mpr ⟨hξ.1.le, hξ.2⟩)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ _
      exact continuous_const.mul (by fun_prop)
  have heq : gvM a = fun x : ℝ =>
      (∫ ξ in Set.Ioc (-1 : ℝ) 1, gvHatM a ξ * Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))).re := by
    ext x; unfold gvM; rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [heq]
  exact Complex.continuous_re.comp hcont_int

lemma continuous_gvm {a : ℝ} (ha : 0 < a) : Continuous (gvm a) := by
  set C : ℝ := (1 - Real.exp (-a))⁻¹ + (1 + a * ((1 - Real.exp (-a))⁻¹ + 1)) / (2 * Real.pi) + 1
  have hcont_int : Continuous (fun x : ℝ =>
      ∫ ξ in Set.Ioc (-1 : ℝ) 1, gvHatm a ξ * Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))) := by
    refine MeasureTheory.continuous_of_dominated (bound := fun _ => C) ?_ ?_
      (integrableOn_const (by simp)) ?_
    · intro x
      have hm : Measurable (gvHatm a) :=
        (measurable_gvHatM ha).sub (Complex.continuous_ofReal.comp (continuous_const.sub continuous_abs)).measurable
      exact (hm.mul (by fun_prop : Continuous fun ξ : ℝ =>
        Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))).measurable).aestronglyMeasurable
    · intro x
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
      rw [norm_mul, show ‖Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))‖ = 1 by
        rw [Complex.norm_exp]; simp [Complex.mul_re], mul_one]
      exact norm_gvHatm_le ha (abs_le.mpr ⟨hξ.1.le, hξ.2⟩)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ _
      exact continuous_const.mul (by fun_prop)
  have heq : gvm a = fun x : ℝ =>
      (∫ ξ in Set.Ioc (-1 : ℝ) 1, gvHatm a ξ * Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))).re := by
    ext x; unfold gvm; rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [heq]
  exact Complex.continuous_re.comp hcont_int

/-- Elementary Fejér triangle Fourier integral:
    `∫_{-1}^1 (1 - |ξ|) e^{2πi y ξ} dξ = (sin(π y) / (π y))²` for `y ≠ 0`. -/
lemma integral_fejer_exp {y : ℝ} (hy : y ≠ 0) :
    ∫ ξ in (-1 : ℝ)..1, ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * (y : ℂ) * (ξ : ℂ)) =
      (((Real.sin (Real.pi * y) / (Real.pi * y)) ^ 2 : ℝ) : ℂ) := by
  set c : ℂ := 2 * (Real.pi : ℂ) * I * (y : ℂ)
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero)
      (by exact_mod_cast hy)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := (-1 : ℝ)) (b := 0) (c := 1)
    ((by fun_prop : Continuous fun ξ : ℝ => ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (c * (ξ : ℂ))).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun ξ : ℝ => ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (c * (ξ : ℂ))).intervalIntegrable _ _)).symm
  have h1 : ∫ ξ in (-1 : ℝ)..0, ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (c * (ξ : ℂ)) =
      ∫ ξ in (-1 : ℝ)..0, ((1 + ξ : ℝ) : ℂ) * Complex.exp (c * (ξ : ℂ)) := by
    refine intervalIntegral.integral_congr fun ξ hξ => ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hξ
    rw [abs_of_nonpos hξ.2]; ring_nf
  have h2 : ∫ ξ in (0 : ℝ)..1, ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (c * (ξ : ℂ)) =
      ∫ ξ in (0 : ℝ)..1, ((1 - ξ : ℝ) : ℂ) * Complex.exp (c * (ξ : ℂ)) := by
    refine intervalIntegral.integral_congr fun ξ hξ => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hξ
    rw [abs_of_nonneg hξ.1]
  have hd1 : ∀ ξ : ℝ, HasDerivAt
      (fun t : ℝ => ((1 + (t : ℂ)) / c - 1 / c ^ 2) * Complex.exp (c * (t : ℂ)))
      (((1 + ξ : ℝ) : ℂ) * Complex.exp (c * (ξ : ℂ))) ξ := fun ξ => by
    have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) ξ := Complex.ofRealCLM.hasDerivAt
    have hA : HasDerivAt (fun t : ℝ => (1 + (t : ℂ)) / c - 1 / c ^ 2) (1 / c) ξ := by
      have h := (((hasDerivAt_const ξ (1 : ℂ)).add hof).div_const c).sub_const (1 / c ^ 2)
      convert h using 1; ring
    have hE : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ))) (Complex.exp (c * (ξ : ℂ)) * c) ξ := by
      have h : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ))) (Complex.exp (c * (ξ : ℂ)) * (c * 1)) ξ :=
        (Complex.hasDerivAt_exp (c * (ξ : ℂ))).comp ξ (hof.const_mul c)
      simpa [mul_one] using h
    have hP := hA.mul hE
    convert hP using 1
    push_cast; field_simp [hc]; ring
  have hd2 : ∀ ξ : ℝ, HasDerivAt
      (fun t : ℝ => ((1 - (t : ℂ)) / c + 1 / c ^ 2) * Complex.exp (c * (t : ℂ)))
      (((1 - ξ : ℝ) : ℂ) * Complex.exp (c * (ξ : ℂ))) ξ := fun ξ => by
    have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) ξ := Complex.ofRealCLM.hasDerivAt
    have hA : HasDerivAt (fun t : ℝ => (1 - (t : ℂ)) / c + 1 / c ^ 2) (-(1 / c)) ξ := by
      have h : HasDerivAt (fun t : ℝ => (1 - (t : ℂ)) / c + 1 / c ^ 2) ((0 - 1) / c) ξ :=
        (((hasDerivAt_const ξ (1 : ℂ)).sub hof).div_const c).add_const (1 / c ^ 2)
      convert h using 1; ring
    have hE : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ))) (Complex.exp (c * (ξ : ℂ)) * c) ξ := by
      have h : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ))) (Complex.exp (c * (ξ : ℂ)) * (c * 1)) ξ :=
        (Complex.hasDerivAt_exp (c * (ξ : ℂ))).comp ξ (hof.const_mul c)
      simpa [mul_one] using h
    have hP := hA.mul hE
    convert hP using 1
    push_cast; field_simp [hc]; ring
  have hI1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ => hd1 ξ)
    ((by fun_prop : Continuous fun ξ : ℝ => ((1 + ξ : ℝ) : ℂ) * Complex.exp (c * (ξ : ℂ))).intervalIntegrable (-1) 0)
  have hI2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ => hd2 ξ)
    ((by fun_prop : Continuous fun ξ : ℝ => ((1 - ξ : ℝ) : ℂ) * Complex.exp (c * (ξ : ℂ))).intervalIntegrable 0 1)
  have hsum : ∫ ξ in (-1 : ℝ)..1, ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (c * (ξ : ℂ)) =
      (Complex.exp c - 2 + Complex.exp (-c)) / c ^ 2 := by
    rw [hsplit, h1, h2, hI1, hI2]
    simp only [Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg, mul_zero,
      Complex.exp_zero, mul_one, mul_neg]
    ring
  rw [show (fun ξ : ℝ => ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * (y : ℂ) * (ξ : ℂ))) =
      fun ξ : ℝ => ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (c * (ξ : ℂ)) by ext ξ; dsimp only [c]]
  rw [hsum]
  have hhalf : c = 2 * ((Real.pi * y : ℝ) : ℂ) * I := by dsimp only [c]; push_cast; ring
  have hsin : Complex.exp c - 2 + Complex.exp (-c) = -4 * (Complex.sin ((Real.pi * y : ℝ) : ℂ)) ^ 2 := by
    rw [hhalf, Complex.sin]
    have he1 : Complex.exp (2 * ((Real.pi * y : ℝ) : ℂ) * I) =
        (Complex.exp (((Real.pi * y : ℝ) : ℂ) * I)) ^ 2 := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    have he2 : Complex.exp (-(2 * ((Real.pi * y : ℝ) : ℂ) * I)) =
        (Complex.exp (-(((Real.pi * y : ℝ) : ℂ) * I))) ^ 2 := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    have hprod : Complex.exp (((Real.pi * y : ℝ) : ℂ) * I) *
        Complex.exp (-(((Real.pi * y : ℝ) : ℂ) * I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hneg_arg : -(((Real.pi * y : ℝ) : ℂ)) * I = -(((Real.pi * y : ℝ) : ℂ) * I) := by ring
    rw [he1, he2, hneg_arg, div_pow, mul_pow, Complex.I_sq]
    linear_combination 2 * hprod
  rw [hsin, hhalf, ← Complex.ofReal_sin]
  have hpiy : ((Real.pi * y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero Real.pi_ne_zero hy
  have hcast : (((Real.sin (Real.pi * y) / (Real.pi * y)) ^ 2 : ℝ) : ℂ) =
      ((Real.sin (Real.pi * y) : ℂ) / ((Real.pi * y : ℝ) : ℂ)) ^ 2 := by push_cast; rfl
  rw [hcast, div_pow, mul_pow, mul_pow, Complex.I_sq]
  field_simp [hpiy]
  ring

/-- Elementary sign Fourier integral:
    `∫_{-1}^1 sgn(ξ) e^{2πi y ξ} dξ = 2 i sin²(π y) / (π y)` for `y ≠ 0`. -/
lemma integral_sgn_exp {y : ℝ} (hy : y ≠ 0) :
    ∫ ξ in (-1 : ℝ)..1, (if 0 ≤ ξ then (1 : ℂ) else -1) * Complex.exp (2 * Real.pi * I * (y : ℂ) * (ξ : ℂ)) =
      2 * I * (((Real.sin (Real.pi * y) ^ 2 / (Real.pi * y) : ℝ) : ℂ)) := by
  set c : ℂ := 2 * (Real.pi : ℂ) * I * (y : ℂ)
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero)
      (by exact_mod_cast hy)
  have hI_neg : ∫ ξ in (-1 : ℝ)..0, (if 0 ≤ ξ then (1 : ℂ) else -1) * Complex.exp (c * (ξ : ℂ)) =
      ∫ ξ in (-1 : ℝ)..0, -Complex.exp (c * (ξ : ℂ)) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ∉ ({(0 : ℝ)} : Set ℝ) :=
      compl_mem_ae_iff.mpr (by simp)
    filter_upwards [hae] with ξ hξ0 hξ
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hξ
    have hlt : ξ < 0 := lt_of_le_of_ne hξ.2 (Set.notMem_singleton_iff.mp hξ0)
    simp [not_le.mpr hlt]
  have hI_pos : ∫ ξ in (0 : ℝ)..1, (if 0 ≤ ξ then (1 : ℂ) else -1) * Complex.exp (c * (ξ : ℂ)) =
      ∫ ξ in (0 : ℝ)..1, Complex.exp (c * (ξ : ℂ)) := by
    refine intervalIntegral.integral_congr fun ξ hξ => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hξ
    simp [hξ.1]
  have hint1 : IntervalIntegrable (fun ξ : ℝ => (if 0 ≤ ξ then (1 : ℂ) else -1) * Complex.exp (c * (ξ : ℂ)))
      volume (-1) 0 := by
    refine ((by fun_prop : Continuous fun ξ : ℝ => -Complex.exp (c * (ξ : ℂ))).intervalIntegrable (-1) 0).congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [compl_mem_ae_iff.mpr (show volume ({(0 : ℝ)} : Set ℝ) = 0 by simp)] with ξ hξ0 hξ
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hξ
    simp [not_le.mpr (lt_of_le_of_ne hξ.2 (Set.notMem_singleton_iff.mp hξ0))]
  have hint2 : IntervalIntegrable (fun ξ : ℝ => (if 0 ≤ ξ then (1 : ℂ) else -1) * Complex.exp (c * (ξ : ℂ)))
      volume 0 1 := by
    refine ((by fun_prop : Continuous fun ξ : ℝ => Complex.exp (c * (ξ : ℂ))).intervalIntegrable 0 1).congr ?_
    intro ξ hξ
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hξ
    simp [hξ.1.le]
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hd : ∀ ξ : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c)
      (Complex.exp (c * (ξ : ℂ))) ξ := fun ξ => by
    have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) ξ := Complex.ofRealCLM.hasDerivAt
    have hE : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ))) (Complex.exp (c * (ξ : ℂ)) * c) ξ := by
      have h1 : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ))) (Complex.exp (c * (ξ : ℂ)) * (c * 1)) ξ :=
        (Complex.hasDerivAt_exp (c * (ξ : ℂ))).comp ξ (hof.const_mul c)
      simpa [mul_one] using h1
    convert hE.div_const c using 1
    field_simp [hc]
  have hE1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ => (hd ξ).neg)
    ((by fun_prop : Continuous fun ξ : ℝ => -Complex.exp (c * (ξ : ℂ))).intervalIntegrable (-1) 0)
  have hE2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ => hd ξ)
    ((by fun_prop : Continuous fun ξ : ℝ => Complex.exp (c * (ξ : ℂ))).intervalIntegrable 0 1)
  have hsum : ∫ ξ in (-1 : ℝ)..1, (if 0 ≤ ξ then (1 : ℂ) else -1) * Complex.exp (c * (ξ : ℂ)) =
      (Complex.exp c - 2 + Complex.exp (-c)) / c := by
    rw [hsplit, hI_neg, hI_pos, hE1, hE2]
    change (-(Complex.exp (c * (0 : ℂ)) / c) - -(Complex.exp (c * ((-1 : ℝ) : ℂ)) / c)) +
        (Complex.exp (c * (1 : ℂ)) / c - Complex.exp (c * (0 : ℂ)) / c) =
      (Complex.exp c - 2 + Complex.exp (-c)) / c
    simp only [Complex.ofReal_neg, Complex.ofReal_one, mul_zero, Complex.exp_zero, mul_neg, mul_one]
    ring
  rw [show (fun ξ : ℝ => (if 0 ≤ ξ then (1 : ℂ) else -1) * Complex.exp (2 * Real.pi * I * (y : ℂ) * (ξ : ℂ))) =
      fun ξ : ℝ => (if 0 ≤ ξ then (1 : ℂ) else -1) * Complex.exp (c * (ξ : ℂ)) by ext ξ; dsimp only [c]]
  rw [hsum]
  have hhalf : c = 2 * ((Real.pi * y : ℝ) : ℂ) * I := by dsimp only [c]; push_cast; ring
  have hsin : Complex.exp c - 2 + Complex.exp (-c) = -4 * (Complex.sin ((Real.pi * y : ℝ) : ℂ)) ^ 2 := by
    rw [hhalf, Complex.sin]
    have he1 : Complex.exp (2 * ((Real.pi * y : ℝ) : ℂ) * I) =
        (Complex.exp (((Real.pi * y : ℝ) : ℂ) * I)) ^ 2 := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    have he2 : Complex.exp (-(2 * ((Real.pi * y : ℝ) : ℂ) * I)) =
        (Complex.exp (-(((Real.pi * y : ℝ) : ℂ) * I))) ^ 2 := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    have hprod : Complex.exp (((Real.pi * y : ℝ) : ℂ) * I) *
        Complex.exp (-(((Real.pi * y : ℝ) : ℂ) * I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hneg_arg : -(((Real.pi * y : ℝ) : ℂ)) * I = -(((Real.pi * y : ℝ) : ℂ) * I) := by ring
    rw [he1, he2, hneg_arg, div_pow, mul_pow, Complex.I_sq]
    linear_combination 2 * hprod
  rw [hsin, hhalf, ← Complex.ofReal_sin]
  have hpiy : ((Real.pi * y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero Real.pi_ne_zero hy
  have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hcast : ((Real.sin (Real.pi * y) ^ 2 / (Real.pi * y) : ℝ) : ℂ) =
      ((Real.sin (Real.pi * y) : ℂ) ^ 2) / ((Real.pi * y : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast]
  field_simp [hpiy, I_ne_zero]
  linear_combination -4 * ((Real.sin (Real.pi * y) : ℂ) ^ 2) * hI2

/-! ### 3. Geometric Series Expansion & Laplace Proof of `gvm a x ≤ e^{-a x} 1_{[0, ∞)}(x) ≤ gvM a x` -/

lemma sin_pi_sub_int_sq (x : ℝ) (n : ℤ) :
    Real.sin (Real.pi * (x - n)) ^ 2 = Real.sin (Real.pi * x) ^ 2 := by
  have h : Real.pi * (x - n) = Real.pi * x - (n : ℝ) * Real.pi := by ring
  rw [h, Real.sin_sub_int_mul_pi]
  rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk; simp [show (-1 : ℝ) ^ (k + k) = 1 by rw [← two_mul, zpow_mul]; norm_num]
  · subst hk
    have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
      rw [zpow_add₀ (by norm_num), zpow_mul]; norm_num
    rw [hpow]; ring

lemma gvS_eq_tsum {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    gvS a ξ = ∑' n : ℕ, Complex.exp (-(a : ℂ) * (n : ℂ) - 2 * Real.pi * I * (n : ℂ) * (ξ : ℂ)) := by
  unfold gvS
  set r : ℂ := Complex.exp (-(a : ℂ) - 2 * Real.pi * I * (ξ : ℂ))
  have hr : ‖r‖ < 1 := by
    rw [norm_exp_neg_a_sub]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  rw [← tsum_geometric_of_norm_lt_one hr]
  congr 1; ext n
  rw [← Complex.exp_nat_mul]
  congr 1; ring

lemma gvM_eq_series {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : ∀ n : ℤ, x ≠ n) :
    gvM a x = (Real.sin (Real.pi * x) / Real.pi) ^ 2 *
      (1 / x ^ 2 + bernNeg a / x +
        ∑' n : ℕ, Real.exp (-a * ((n + 1 : ℕ) : ℝ)) *
          (1 / (x - ((n + 1 : ℕ) : ℝ)) ^ 2 - a / (x - ((n + 1 : ℕ) : ℝ)))) := by
  have hx0 : x ≠ 0 := by simpa using hx 0
  have hxn : ∀ n : ℕ, x - (n : ℝ) ≠ 0 := fun n h => hx n (sub_eq_zero.mp h)
  -- Express `gvHatM a ξ * exp(2πi x ξ)` as `f0 ξ + ∑' n, g n ξ` where `n` runs over `n + 1 ≥ 1`
  let f0 : ℝ → ℂ := fun ξ =>
    (((1 - |ξ| : ℝ) : ℂ) +
      (if 0 ≤ ξ then (1 : ℂ) else -1) * ((bernNeg a : ℂ) / (2 * Real.pi * I))) *
      Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))
  let gTerm : ℕ → ℝ → ℂ := fun n ξ =>
    (((1 - |ξ| : ℝ) : ℂ) -
      (if 0 ≤ ξ then (1 : ℂ) else -1) * ((a : ℂ) / (2 * Real.pi * I))) *
      Complex.exp (-(a : ℂ) * ((n + 1 : ℕ) : ℂ)) *
      Complex.exp (2 * Real.pi * I * ((x - ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (ξ : ℂ))
  have hS_sub : ∀ ξ : ℝ, gvS a ξ - 1 =
      ∑' n : ℕ, Complex.exp (-(a : ℂ) * ((n + 1 : ℕ) : ℂ) - 2 * Real.pi * I * ((n + 1 : ℕ) : ℂ) * (ξ : ℂ)) := by
    intro ξ
    have hr : ‖Complex.exp (-(a : ℂ) - 2 * Real.pi * I * (ξ : ℂ))‖ < 1 := by
      rw [norm_exp_neg_a_sub]; exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
    have hsumm : Summable (fun n : ℕ =>
        Complex.exp (-(a : ℂ) * (n : ℂ) - 2 * Real.pi * I * (n : ℂ) * (ξ : ℂ))) := by
      refine (summable_geometric_of_norm_lt_one hr).congr fun n => ?_
      rw [← Complex.exp_nat_mul]; congr 1; ring
    rw [gvS_eq_tsum ha ξ, hsumm.tsum_eq_zero_add]
    simp
  have hpt_eq : ∀ ξ : ℝ,
      gvHatM a ξ * Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ)) =
        f0 ξ + ∑' n : ℕ, gTerm n ξ := by
    intro ξ
    have hsplit : gvHatM a ξ =
        (((1 - |ξ| : ℝ) : ℂ) + (if 0 ≤ ξ then (1 : ℂ) else -1) * ((bernNeg a : ℂ) / (2 * Real.pi * I))) +
        (((1 - |ξ| : ℝ) : ℂ) - (if 0 ≤ ξ then (1 : ℂ) else -1) * ((a : ℂ) / (2 * Real.pi * I))) *
          (gvS a ξ - 1) := by
      unfold gvHatM; ring
    rw [hsplit, add_mul, hS_sub ξ, ← tsum_mul_left, ← tsum_mul_right]
    congr 1; congr 1; ext n
    dsimp only [gTerm]
    rw [mul_assoc _ (Complex.exp _) (Complex.exp _), ← Complex.exp_add,
      mul_assoc _ (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
    congr 2; push_cast; ring
  have hBound_g : ∀ n : ℕ, ∀ ξ ∈ Set.uIcc (-1 : ℝ) 1,
      ‖gTerm n ξ‖ ≤ (1 + a / (2 * Real.pi)) * Real.exp (-a * ((n + 1 : ℕ) : ℝ)) := by
    intro n ξ hξ
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hξ
    have habs : |ξ| ≤ 1 := abs_le.mpr hξ
    dsimp only [gTerm]
    rw [norm_mul, norm_mul]
    have he1 : ‖Complex.exp (-(a : ℂ) * ((n + 1 : ℕ) : ℂ))‖ = Real.exp (-a * ((n + 1 : ℕ) : ℝ)) := by
      rw [Complex.norm_exp]; congr 1; simp
    have he2 : ‖Complex.exp (2 * Real.pi * I * ((x - ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (ξ : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    rw [he1, he2, mul_one]
    have hsign : ‖if 0 ≤ ξ then (1 : ℂ) else -1‖ = 1 := by split_ifs <;> simp
    have hden : ‖(2 * (Real.pi : ℂ) * I)‖ = 2 * Real.pi := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    have h1m : ‖((1 - |ξ| : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith [abs_nonneg ξ]
    have hfac : ‖((1 - |ξ| : ℝ) : ℂ) - (if 0 ≤ ξ then (1 : ℂ) else -1) * ((a : ℂ) / (2 * Real.pi * I))‖ ≤
        1 + a / (2 * Real.pi) := by
      calc _ ≤ ‖((1 - |ξ| : ℝ) : ℂ)‖ + ‖(if 0 ≤ ξ then (1 : ℂ) else -1) * ((a : ℂ) / (2 * Real.pi * I))‖ :=
            norm_sub_le _ _
        _ = ‖((1 - |ξ| : ℝ) : ℂ)‖ + 1 * (a / (2 * Real.pi)) := by
            rw [norm_mul, hsign, norm_div, hden, show ‖(a : ℂ)‖ = a by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]]
        _ ≤ 1 + a / (2 * Real.pi) := by linarith
    exact mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le
  -- Compute `∫_{-1}^1 f0`
  have hInt_f0 : ∫ ξ in (-1 : ℝ)..1, f0 ξ =
      (((Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x ^ 2 + bernNeg a / x) : ℝ) : ℂ) := by
    have hfejer := integral_fejer_exp hx0
    have hsgn := integral_sgn_exp hx0
    have hi1 : IntervalIntegrable (fun ξ : ℝ => ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ)))
        volume (-1) 1 :=
      (by fun_prop : Continuous fun ξ : ℝ =>
        ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun ξ : ℝ =>
        ((bernNeg a : ℂ) / (2 * Real.pi * I)) *
          ((if 0 ≤ ξ then (1 : ℂ) else -1) * Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))))
        volume (-1) 1 := by
      refine IntervalIntegrable.const_mul ?_ _
      refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const ?_ ?_
      · exact ((Measurable.ite measurableSet_Ici measurable_const measurable_const).mul
          (by fun_prop : Continuous fun ξ : ℝ =>
            Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))).measurable).aestronglyMeasurable
      · filter_upwards with ξ
        rw [norm_mul, show ‖if 0 ≤ ξ then (1 : ℂ) else -1‖ = 1 by split_ifs <;> simp,
          show ‖Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))‖ = 1 by
            rw [Complex.norm_exp]; simp [Complex.mul_re], mul_one]
    have hrew : f0 = fun ξ => ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ)) +
        ((bernNeg a : ℂ) / (2 * Real.pi * I)) *
          ((if 0 ≤ ξ then (1 : ℂ) else -1) * Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))) := by
      ext ξ; dsimp only [f0]; ring
    rw [hrew, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul, hfejer, hsgn]
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx0
    push_cast; field_simp [hpi, hxC, I_ne_zero]
  -- Compute `∫_{-1}^1 gTerm n`
  have hInt_g : ∀ n : ℕ, ∫ ξ in (-1 : ℝ)..1, gTerm n ξ =
      (((Real.sin (Real.pi * x) / Real.pi) ^ 2 *
        (Real.exp (-a * ((n + 1 : ℕ) : ℝ)) *
          (1 / (x - ((n + 1 : ℕ) : ℝ)) ^ 2 - a / (x - ((n + 1 : ℕ) : ℝ)))) : ℝ) : ℂ) := by
    intro n
    set y : ℝ := x - ((n + 1 : ℕ) : ℝ)
    have hy : y ≠ 0 := hxn (n + 1)
    have hfejer := integral_fejer_exp hy
    have hsgn := integral_sgn_exp hy
    have hi1 : IntervalIntegrable (fun ξ : ℝ => ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * (y : ℂ) * (ξ : ℂ)))
        volume (-1) 1 :=
      (by fun_prop : Continuous fun ξ : ℝ =>
        ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * (y : ℂ) * (ξ : ℂ))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun ξ : ℝ =>
        ((a : ℂ) / (2 * Real.pi * I)) *
          ((if 0 ≤ ξ then (1 : ℂ) else -1) * Complex.exp (2 * Real.pi * I * (y : ℂ) * (ξ : ℂ))))
        volume (-1) 1 := by
      refine IntervalIntegrable.const_mul ?_ _
      refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const ?_ ?_
      · exact ((Measurable.ite measurableSet_Ici measurable_const measurable_const).mul
          (by fun_prop : Continuous fun ξ : ℝ =>
            Complex.exp (2 * Real.pi * I * (y : ℂ) * (ξ : ℂ))).measurable).aestronglyMeasurable
      · filter_upwards with ξ
        rw [norm_mul, show ‖if 0 ≤ ξ then (1 : ℂ) else -1‖ = 1 by split_ifs <;> simp,
          show ‖Complex.exp (2 * Real.pi * I * (y : ℂ) * (ξ : ℂ))‖ = 1 by
            rw [Complex.norm_exp]; simp [Complex.mul_re], mul_one]
    have hrew : gTerm n = fun ξ => Complex.exp (-(a : ℂ) * ((n + 1 : ℕ) : ℂ)) *
        (((1 - |ξ| : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * (y : ℂ) * (ξ : ℂ)) -
         ((a : ℂ) / (2 * Real.pi * I)) *
          ((if 0 ≤ ξ then (1 : ℂ) else -1) * Complex.exp (2 * Real.pi * I * (y : ℂ) * (ξ : ℂ)))) := by
      ext ξ; dsimp only [gTerm, y]; ring
    rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, hfejer, hsgn]
    have hsin_eq : Real.sin (Real.pi * y) ^ 2 = Real.sin (Real.pi * x) ^ 2 := by
      dsimp only [y]
      have hcast : (x - ((n + 1 : ℕ) : ℝ)) = x - (((n + 1 : ℕ) : ℤ) : ℝ) := by push_cast; rfl
      rw [hcast]
      exact sin_pi_sub_int_sq x (n + 1 : ℕ)
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy
    have hexpC : Complex.exp (-(a : ℂ) * ((n + 1 : ℕ) : ℂ)) =
        ((Real.exp (-a * ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hexpC, div_pow, hsin_eq]
    push_cast; field_simp [hpi, hyC, I_ne_zero]
  -- Swap `∫_{-1}^1` and `∑' n` using `MeasureTheory.integral_tsum` on `volume.restrict (Set.Ioc (-1) 1)`
  have hSwap : ∫ ξ in (-1 : ℝ)..1, (∑' n : ℕ, gTerm n ξ) = ∑' n : ℕ, ∫ ξ in (-1 : ℝ)..1, gTerm n ξ := by
    simp only [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hmeas_g : ∀ n : ℕ, AEStronglyMeasurable (gTerm n) (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := fun n => by
      dsimp only [gTerm]
      have hmIf : Measurable (fun ξ : ℝ => if 0 ≤ ξ then (1 : ℂ) else -1) :=
        Measurable.ite measurableSet_Ici measurable_const measurable_const
      exact ((((Complex.continuous_ofReal.comp (continuous_const.sub continuous_abs)).measurable.sub
        (hmIf.mul measurable_const)).mul measurable_const).mul
        (by fun_prop : Continuous fun ξ : ℝ =>
          Complex.exp (2 * Real.pi * I * ((x - ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (ξ : ℂ))).measurable).aestronglyMeasurable
    have hsum_lint : ∑' n : ℕ, ∫⁻ ξ in Set.Ioc (-1 : ℝ) 1, ‖gTerm n ξ‖ₑ ≠ ⊤ := by
      have hle : ∀ n : ℕ, ∫⁻ ξ in Set.Ioc (-1 : ℝ) 1, ‖gTerm n ξ‖ₑ ≤
          ENNReal.ofReal (2 * ((1 + a / (2 * Real.pi)) * Real.exp (-a * ((n + 1 : ℕ) : ℝ)))) := by
        intro n
        calc ∫⁻ ξ in Set.Ioc (-1 : ℝ) 1, ‖gTerm n ξ‖ₑ
            ≤ ∫⁻ _ξ in Set.Ioc (-1 : ℝ) 1,
                ENNReal.ofReal ((1 + a / (2 * Real.pi)) * Real.exp (-a * ((n + 1 : ℕ) : ℝ))) := by
              refine setLIntegral_mono_ae measurable_const.aemeasurable ?_
              refine Eventually.of_forall fun ξ hξ => ?_
              rw [← ofReal_norm_eq_enorm]
              exact ENNReal.ofReal_le_ofReal (hBound_g n ξ (by
                rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; exact ⟨hξ.1.le, hξ.2⟩))
          _ = ENNReal.ofReal ((1 + a / (2 * Real.pi)) * Real.exp (-a * ((n + 1 : ℕ) : ℝ))) *
                volume (Set.Ioc (-1 : ℝ) 1) := by rw [setLIntegral_const]
          _ = ENNReal.ofReal (2 * ((1 + a / (2 * Real.pi)) * Real.exp (-a * ((n + 1 : ℕ) : ℝ)))) := by
              rw [Real.volume_Ioc, show (1 : ℝ) - (-1) = 2 by norm_num,
                ← ENNReal.ofReal_mul (by positivity), mul_comm]
      have hsummR : Summable (fun n : ℕ =>
          2 * ((1 + a / (2 * Real.pi)) * Real.exp (-a * ((n + 1 : ℕ) : ℝ)))) := by
        have h1 : Summable (fun n : ℕ => (Real.exp (-a)) ^ n) :=
          summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
        refine (h1.mul_left (2 * (1 + a / (2 * Real.pi)) * Real.exp (-a))).congr fun n => ?_
        rw [← Real.exp_nat_mul]
        have hexp : Real.exp (-a) * Real.exp ((n : ℝ) * -a) = Real.exp (-a * ((n + 1 : ℕ) : ℝ)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        calc 2 * (1 + a / (2 * Real.pi)) * Real.exp (-a) * Real.exp ((n : ℝ) * -a)
            = 2 * ((1 + a / (2 * Real.pi)) * (Real.exp (-a) * Real.exp ((n : ℝ) * -a))) := by ring
          _ = 2 * ((1 + a / (2 * Real.pi)) * Real.exp (-a * ((n + 1 : ℕ) : ℝ))) := by rw [hexp]
      refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hle) ?_)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsummR]
      exact ENNReal.ofReal_lt_top
    exact MeasureTheory.integral_tsum hmeas_g hsum_lint
  have hint_f0 : IntervalIntegrable f0 volume (-1) 1 := by
    refine IntervalIntegrable.mono_fun' (g := fun _ => 1 + 1 / (2 * Real.pi)) intervalIntegrable_const ?_ ?_
    · dsimp only [f0]
      have hmIf : Measurable (fun ξ : ℝ => if 0 ≤ ξ then (1 : ℂ) else -1) :=
        Measurable.ite measurableSet_Ici measurable_const measurable_const
      exact (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_abs)).measurable.add
        (hmIf.mul measurable_const)).mul
        (by fun_prop : Continuous fun ξ : ℝ =>
          Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))).measurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with ξ hξ
      have hξ' : ξ ∈ Set.Icc (-1 : ℝ) 1 := by
        simpa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using Set.uIoc_subset_uIcc hξ
      dsimp only [f0]
      rw [norm_mul, show ‖Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))‖ = 1 by
        rw [Complex.norm_exp]; simp [Complex.mul_re], mul_one]
      have hsign : ‖if 0 ≤ ξ then (1 : ℂ) else -1‖ = 1 := by split_ifs <;> simp
      have hden : ‖(2 * (Real.pi : ℂ) * I)‖ = 2 * Real.pi := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
      have h1m : ‖((1 - |ξ| : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [abs_le.mpr hξ'])]
        linarith [abs_nonneg ξ]
      have hb : ‖(bernNeg a : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (bernNeg_pos ha.le)]
        exact bernNeg_le_one ha.le
      calc _ ≤ ‖((1 - |ξ| : ℝ) : ℂ)‖ + ‖(if 0 ≤ ξ then (1 : ℂ) else -1) * ((bernNeg a : ℂ) / (2 * Real.pi * I))‖ :=
            norm_add_le _ _
        _ = ‖((1 - |ξ| : ℝ) : ℂ)‖ + 1 * (‖(bernNeg a : ℂ)‖ / (2 * Real.pi)) := by rw [norm_mul, hsign, norm_div, hden]
        _ ≤ 1 + 1 * (1 / (2 * Real.pi)) := by gcongr
        _ = 1 + 1 / (2 * Real.pi) := by ring
  have hint_sum : IntervalIntegrable (fun ξ : ℝ => ∑' n : ℕ, gTerm n ξ) volume (-1) 1 := by
    have hM_int : IntervalIntegrable (fun ξ : ℝ => gvHatM a ξ * Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ)))
        volume (-1) 1 := by
      refine IntervalIntegrable.mono_fun'
        (g := fun _ => (1 - Real.exp (-a))⁻¹ + (1 + a * ((1 - Real.exp (-a))⁻¹ + 1)) / (2 * Real.pi))
        intervalIntegrable_const ?_ ?_
      · exact ((measurable_gvHatM ha).mul (by fun_prop : Continuous fun ξ : ℝ =>
          Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))).measurable).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_uIoc] with ξ hξ
        have hξ' : ξ ∈ Set.Icc (-1 : ℝ) 1 := by
          simpa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using Set.uIoc_subset_uIcc hξ
        rw [norm_mul, show ‖Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))‖ = 1 by
          rw [Complex.norm_exp]; simp [Complex.mul_re], mul_one]
        exact norm_gvHatM_le ha (abs_le.mpr hξ')
    have heq : (fun ξ : ℝ => ∑' n : ℕ, gTerm n ξ) = fun ξ =>
        gvHatM a ξ * Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ)) - f0 ξ := by
      ext ξ; rw [hpt_eq ξ]; ring
    rw [heq]
    exact hM_int.sub hint_f0
  unfold gvM
  rw [show (fun ξ : ℝ => gvHatM a ξ * Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))) =
      fun ξ => f0 ξ + ∑' n : ℕ, gTerm n ξ from funext hpt_eq]
  rw [intervalIntegral.integral_add hint_f0 hint_sum, hInt_f0, hSwap]
  simp_rw [hInt_g]
  rw [Complex.add_re, Complex.ofReal_re, ← Complex.ofReal_tsum, Complex.ofReal_re, tsum_mul_left]
  ring

lemma gvm_eq_sub_fejer {a : ℝ} (ha : 0 < a) {x : ℝ} (hx0 : x ≠ 0) :
    gvm a x = gvM a x - (Real.sin (Real.pi * x) / (Real.pi * x)) ^ 2 := by
  unfold gvm gvM gvHatm
  have h1 : IntervalIntegrable (fun ξ : ℝ => gvHatM a ξ * Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ)))
      volume (-1) 1 := by
    refine IntervalIntegrable.mono_fun'
      (g := fun _ => (1 - Real.exp (-a))⁻¹ + (1 + a * ((1 - Real.exp (-a))⁻¹ + 1)) / (2 * Real.pi))
      intervalIntegrable_const ?_ ?_
    · exact ((measurable_gvHatM ha).mul (by fun_prop : Continuous fun ξ : ℝ =>
        Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))).measurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with ξ hξ
      have hξ' : ξ ∈ Set.Icc (-1 : ℝ) 1 := by
        simpa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using Set.uIoc_subset_uIcc hξ
      rw [norm_mul, show ‖Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))‖ = 1 by
        rw [Complex.norm_exp]; simp [Complex.mul_re], mul_one]
      exact norm_gvHatM_le ha (abs_le.mpr hξ')
  have h2 : IntervalIntegrable (fun ξ : ℝ => ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ)))
      volume (-1) 1 :=
    (by fun_prop : Continuous fun ξ : ℝ =>
      ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))).intervalIntegrable _ _
  rw [show (fun ξ : ℝ => (gvHatM a ξ - ((1 - |ξ| : ℝ) : ℂ)) * Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))) =
      fun ξ => gvHatM a ξ * Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ)) -
        ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * (x : ℂ) * (ξ : ℂ)) by ext ξ; ring]
  rw [intervalIntegral.integral_sub h1 h2, Complex.sub_re, integral_fejer_exp hx0, Complex.ofReal_re]

lemma gvm_eq_series {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : ∀ n : ℤ, x ≠ n) :
    gvm a x = (Real.sin (Real.pi * x) / Real.pi) ^ 2 *
      (bernNeg a / x +
        ∑' n : ℕ, Real.exp (-a * ((n + 1 : ℕ) : ℝ)) *
          (1 / (x - ((n + 1 : ℕ) : ℝ)) ^ 2 - a / (x - ((n + 1 : ℕ) : ℝ)))) := by
  have hx0 : x ≠ 0 := by simpa using hx 0
  rw [gvm_eq_sub_fejer ha hx0, gvM_eq_series ha hx]
  have hfeq : (Real.sin (Real.pi * x) / (Real.pi * x)) ^ 2 =
      (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x ^ 2) := by
    field_simp [Real.pi_ne_zero, hx0]
  rw [hfeq]; ring

/-! ### 4. Elementary Laplace Integrals & Positivity of `gvM a x - e^{-a x} 1_{[0,∞)}(x)` and `e^{-a x} 1_{[0,∞)}(x) - gvm a x` -/

lemma integral_Ioi_exp_neg_mul {y : ℝ} (hy : 0 < y) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-y * t) = 1 / y := by
  have hd : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun s : ℝ => -Real.exp (-y * s) / y) (Real.exp (-y * t)) t := fun t _ => by
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-y * s)) (Real.exp (-y * t) * (-y)) t := by
      have hc := (Real.hasDerivAt_exp (-y * t)).comp t ((hasDerivAt_id t).const_mul (-y))
      have hfun : (Real.exp ∘ HMul.hMul (-y) : ℝ → ℝ) = fun s : ℝ => Real.exp (-y * s) := by
        ext s; simp [Function.comp_def, neg_mul]
      rw [hfun, mul_one] at hc
      exact hc
    convert (h1.neg).div_const y using 1
    field_simp [hy.ne']
  have hlim : Tendsto (fun s : ℝ => -Real.exp (-y * s) / y) atTop (𝓝 0) := by
    have hneg : Tendsto (fun s : ℝ => -y * s) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hy) tendsto_id
    have hexp : Tendsto (fun s : ℝ => Real.exp (-y * s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg
    simpa using (hexp.neg).div_const y
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-y * t)) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hy) 0
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim
  simp only [mul_zero, Real.exp_zero, zero_sub, neg_div, neg_neg] at h
  exact h

lemma integral_Ioi_mul_exp_neg_mul {y : ℝ} (hy : 0 < y) :
    ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-y * t) = 1 / y ^ 2 := by
  let F : ℝ → ℝ := fun s => -(s / y + 1 / y ^ 2) * Real.exp (-y * s)
  have hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (t * Real.exp (-y * t)) t := fun t _ => by
    have hA : HasDerivAt (fun s : ℝ => -(s / y + 1 / y ^ 2)) (-(1 / y)) t :=
      (((hasDerivAt_id t).div_const y).add_const (1 / y ^ 2)).neg
    have hE : HasDerivAt (fun s : ℝ => Real.exp (-y * s)) (Real.exp (-y * t) * (-y)) t := by
      have hc := (Real.hasDerivAt_exp (-y * t)).comp t ((hasDerivAt_id t).const_mul (-y))
      have hfun : (Real.exp ∘ HMul.hMul (-y) : ℝ → ℝ) = fun s : ℝ => Real.exp (-y * s) := by
        ext s; simp [Function.comp_def, neg_mul]
      rw [hfun, mul_one] at hc
      exact hc
    convert hA.mul hE using 1
    field_simp [hy.ne']; ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => (y * s) * Real.exp (-(y * s))) atTop (𝓝 0) := by
      have hsub := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have hcomp := hsub.comp (Tendsto.const_mul_atTop hy tendsto_id)
      refine hcomp.congr fun s => ?_
      simp [pow_one]
    have h2 : Tendsto (fun s : ℝ => Real.exp (-y * s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hy) tendsto_id)
    have hcomb : Tendsto (fun s : ℝ => -(1 / y ^ 2) * ((y * s) * Real.exp (-(y * s)) + Real.exp (-y * s)))
        atTop (𝓝 (-(1 / y ^ 2) * (0 + 0))) := (h1.add h2).const_mul _
    simp only [add_zero, mul_zero] at hcomb
    refine hcomb.congr fun s => ?_
    dsimp only [F]; rw [neg_mul]; field_simp [hy.ne']
  have hint : IntegrableOn (fun t : ℝ => t * Real.exp (-y * t)) (Set.Ioi 0) volume := by
    have hhalf : IntegrableOn (fun t : ℝ => (2 / y) * Real.exp (-(y / 2) * t)) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (by linarith : -(y / 2) < 0) 0).const_mul (2 / y)
    refine hhalf.mono' (by fun_prop : Continuous fun t : ℝ => t * Real.exp (-y * t)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt ht) (Real.exp_pos _).le)]
    have hle : (y / 2) * t ≤ Real.exp ((y / 2) * t) := by linarith [Real.add_one_le_exp ((y / 2) * t)]
    have hmul : t ≤ (2 / y) * Real.exp ((y / 2) * t) := by
      have := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 / y by positivity)
      convert this using 1; field_simp [hy.ne']
    calc t * Real.exp (-y * t) ≤ (2 / y) * Real.exp ((y / 2) * t) * Real.exp (-y * t) :=
          mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
      _ = (2 / y) * Real.exp (-(y / 2) * t) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim
  simpa [F] using h

lemma integral_Ioc_sub_exp {a u : ℝ} (hu : u ≠ 0) :
    ∫ t in (0 : ℝ)..a, (a - t) * Real.exp (-t * u) =
      -(1 / u ^ 2 - a / u - Real.exp (-a * u) / u ^ 2) := by
  let F : ℝ → ℝ := fun t => -((a - t) / u - 1 / u ^ 2) * Real.exp (-t * u)
  have hd : ∀ t : ℝ, HasDerivAt F ((a - t) * Real.exp (-t * u)) t := fun t => by
    have hA : HasDerivAt (fun s : ℝ => -((a - s) / u - 1 / u ^ 2)) (1 / u) t := by
      have h1 : HasDerivAt (fun s : ℝ => a - s) (-1 : ℝ) t := by
        have h : HasDerivAt (fun s : ℝ => a - s) (0 - 1 : ℝ) t :=
          (hasDerivAt_const t a).sub (hasDerivAt_id t)
        simpa using h
      convert ((h1.div_const u).sub_const (1 / u ^ 2)).neg using 1; ring
    have hE : HasDerivAt (fun s : ℝ => Real.exp (-s * u)) (Real.exp (-t * u) * (-u)) t := by
      have h1 : HasDerivAt (fun s : ℝ => -s * u) (-u) t := by
        convert (hasDerivAt_neg t).mul_const u using 1; ring
      exact (Real.hasDerivAt_exp (-t * u)).comp t h1
    convert hA.mul hE using 1
    field_simp [hu]; ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous fun t : ℝ => (a - t) * Real.exp (-t * u)).intervalIntegrable 0 a)
  rw [h]; dsimp only [F]
  simp only [sub_self, zero_div, zero_sub, neg_neg, sub_zero, neg_zero, zero_mul, Real.exp_zero, mul_one]
  ring

/-- `gvM a x ≥ 0` and `gvm a x ≤ 0` for all `x < 0` (`x ∉ ℤ`), via the 5-line Laplace integral
    with `bernPos` / `bernNeg` monotonicity! -/
lemma gvM_nonneg_and_gvm_nonpos_of_neg {a x : ℝ} (ha : 0 < a) (hx_neg : x < 0)
    (hx : ∀ n : ℤ, x ≠ n) : 0 ≤ gvM a x ∧ gvm a x ≤ 0 := by
  have hx0 : x ≠ 0 := hx_neg.ne
  have hnx : 0 < -x := neg_pos.mpr hx_neg
  -- Step 1: Rewrite `∑' n, exp(-a*(n+1)) * (1/(x-(n+1))^2 - a/(x-(n+1)))` as `∫_{Ioi 0} exp(x t) bernNeg(t + a)`
  have hterm_laplace : ∀ n : ℕ,
      Real.exp (-a * ((n + 1 : ℕ) : ℝ)) *
        (1 / (x - ((n + 1 : ℕ) : ℝ)) ^ 2 - a / (x - ((n + 1 : ℕ) : ℝ))) =
      ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (x * t) * (t + a) * Real.exp (-(t + a) * ((n + 1 : ℕ) : ℝ)) := by
    intro n
    set y : ℝ := ((n + 1 : ℕ) : ℝ) - x
    have hy : 0 < y := by dsimp only [y]; linarith [show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) by positivity]
    have h1 := integral_Ioi_mul_exp_neg_mul hy
    have h2 := integral_Ioi_exp_neg_mul hy
    have hi1 : IntegrableOn (fun t : ℝ => t * Real.exp (-y * t)) (Set.Ioi 0) volume := by
      have hhalf : IntegrableOn (fun t : ℝ => (2 / y) * Real.exp (-(y / 2) * t)) (Set.Ioi 0) volume :=
        (integrableOn_exp_mul_Ioi (by linarith : -(y / 2) < 0) 0).const_mul (2 / y)
      refine hhalf.mono' (by fun_prop : Continuous fun t : ℝ => t * Real.exp (-y * t)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt ht) (Real.exp_pos _).le)]
      have hle : (y / 2) * t ≤ Real.exp ((y / 2) * t) := by linarith [Real.add_one_le_exp ((y / 2) * t)]
      have hmul : t ≤ (2 / y) * Real.exp ((y / 2) * t) := by
        have := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 / y by positivity)
        convert this using 1; field_simp [hy.ne']
      calc t * Real.exp (-y * t) ≤ (2 / y) * Real.exp ((y / 2) * t) * Real.exp (-y * t) :=
            mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
        _ = (2 / y) * Real.exp (-(y / 2) * t) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hi2 : IntegrableOn (fun t : ℝ => a * Real.exp (-y * t)) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hy) 0).const_mul a
    have hcomb := (integral_add hi1 hi2).symm
    rw [integral_const_mul, h1, h2] at hcomb
    have hrew : (fun t : ℝ => Real.exp (x * t) * (t + a) * Real.exp (-(t + a) * ((n + 1 : ℕ) : ℝ))) =
        fun t => Real.exp (-a * ((n + 1 : ℕ) : ℝ)) * (t * Real.exp (-y * t) + a * Real.exp (-y * t)) := by
      ext t
      have hexp : Real.exp (x * t) * Real.exp (-(t + a) * ((n + 1 : ℕ) : ℝ)) =
          Real.exp (-a * ((n + 1 : ℕ) : ℝ)) * Real.exp (-y * t) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [y]; ring
      calc Real.exp (x * t) * (t + a) * Real.exp (-(t + a) * ((n + 1 : ℕ) : ℝ))
          = (t + a) * (Real.exp (x * t) * Real.exp (-(t + a) * ((n + 1 : ℕ) : ℝ))) := by ring
        _ = (t + a) * (Real.exp (-a * ((n + 1 : ℕ) : ℝ)) * Real.exp (-y * t)) := by rw [hexp]
        _ = Real.exp (-a * ((n + 1 : ℕ) : ℝ)) * (t * Real.exp (-y * t) + a * Real.exp (-y * t)) := by ring
    rw [hrew, integral_const_mul, ← hcomb]
    have hsq : (x - ((n + 1 : ℕ) : ℝ)) ^ 2 = y ^ 2 := by dsimp only [y]; ring
    have hneg : x - ((n + 1 : ℕ) : ℝ) = -y := by dsimp only [y]; ring
    rw [hsq, hneg]; field_simp [hy.ne']; ring
  have hsum_eq :
      (∑' n : ℕ, Real.exp (-a * ((n + 1 : ℕ) : ℝ)) *
        (1 / (x - ((n + 1 : ℕ) : ℝ)) ^ 2 - a / (x - ((n + 1 : ℕ) : ℝ)))) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (x * t) * bernNeg (t + a) := by
    simp_rw [hterm_laplace]
    have hswap : (∑' n : ℕ, ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (x * t) * (t + a) * Real.exp (-(t + a) * ((n + 1 : ℕ) : ℝ))) =
        ∫ t in Set.Ioi (0 : ℝ), ∑' n : ℕ,
          Real.exp (x * t) * (t + a) * Real.exp (-(t + a) * ((n + 1 : ℕ) : ℝ)) := by
      refine (MeasureTheory.integral_tsum (fun n => ?_) ?_).symm
      · exact (by fun_prop : Continuous fun t : ℝ =>
          Real.exp (x * t) * (t + a) * Real.exp (-(t + a) * ((n + 1 : ℕ) : ℝ))).aestronglyMeasurable
      · have hle : ∀ n : ℕ,
            ∫⁻ t in Set.Ioi (0 : ℝ),
              ‖Real.exp (x * t) * (t + a) * Real.exp (-(t + a) * ((n + 1 : ℕ) : ℝ))‖ₑ ≤
            ENNReal.ofReal (Real.exp (-a * ((n + 1 : ℕ) : ℝ)) * (1 / (-x) ^ 2 + a / (-x))) := by
          intro n
          have hnn : ∀ t ∈ Set.Ioi (0 : ℝ),
              0 ≤ Real.exp (x * t) * (t + a) * Real.exp (-(t + a) * ((n + 1 : ℕ) : ℝ)) := fun t ht => by
            have ht0 : 0 < t := ht; positivity
          have hint_n : IntegrableOn (fun t : ℝ =>
              Real.exp (x * t) * (t + a) * Real.exp (-(t + a) * ((n + 1 : ℕ) : ℝ))) (Set.Ioi 0) volume := by
            set y : ℝ := ((n + 1 : ℕ) : ℝ) - x
            have hy : 0 < y := by dsimp only [y]; linarith [show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) by positivity]
            have hhalf : IntegrableOn (fun t : ℝ =>
                Real.exp (-a * ((n + 1 : ℕ) : ℝ)) * ((2 / y + a) * Real.exp (-(y / 2) * t))) (Set.Ioi 0) volume :=
              ((integrableOn_exp_mul_Ioi (by linarith : -(y / 2) < 0) 0).const_mul (2 / y + a)).const_mul _
            refine hhalf.mono' (by fun_prop : Continuous fun t : ℝ =>
              Real.exp (x * t) * (t + a) * Real.exp (-(t + a) * ((n + 1 : ℕ) : ℝ))).aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have ht0 : 0 < t := ht
            rw [Real.norm_of_nonneg (hnn t ht)]
            have hle1 : (y / 2) * t ≤ Real.exp ((y / 2) * t) := by linarith [Real.add_one_le_exp ((y / 2) * t)]
            have ht_le : t ≤ (2 / y) * Real.exp ((y / 2) * t) := by
              have := mul_le_mul_of_nonneg_left hle1 (show 0 ≤ 2 / y by positivity)
              convert this using 1; field_simp [hy.ne']
            have h1_le : (1 : ℝ) ≤ Real.exp ((y / 2) * t) := Real.one_le_exp (by positivity)
            have hta : t + a ≤ (2 / y + a) * Real.exp ((y / 2) * t) := by nlinarith
            have hexp_eq : Real.exp (x * t) * Real.exp (-(t + a) * ((n + 1 : ℕ) : ℝ)) =
                Real.exp (-a * ((n + 1 : ℕ) : ℝ)) * Real.exp (-y * t) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [y]; ring
            calc Real.exp (x * t) * (t + a) * Real.exp (-(t + a) * ((n + 1 : ℕ) : ℝ))
                = (t + a) * (Real.exp (-a * ((n + 1 : ℕ) : ℝ)) * Real.exp (-y * t)) := by
                    rw [← hexp_eq]; ring
              _ ≤ ((2 / y + a) * Real.exp ((y / 2) * t)) *
                    (Real.exp (-a * ((n + 1 : ℕ) : ℝ)) * Real.exp (-y * t)) :=
                    mul_le_mul_of_nonneg_right hta (by positivity)
              _ = Real.exp (-a * ((n + 1 : ℕ) : ℝ)) * ((2 / y + a) * Real.exp (-(y / 2) * t)) := by
                    rw [show ((2 / y + a) * Real.exp ((y / 2) * t)) *
                        (Real.exp (-a * ((n + 1 : ℕ) : ℝ)) * Real.exp (-y * t)) =
                        Real.exp (-a * ((n + 1 : ℕ) : ℝ)) *
                          ((2 / y + a) * (Real.exp ((y / 2) * t) * Real.exp (-y * t))) by ring,
                      ← Real.exp_add]
                    congr 3; ring
          rw [← ofReal_integral_norm_eq_lintegral_enorm hint_n]
          refine ENNReal.ofReal_le_ofReal ?_
          have hnorm_eq : ∫ t in Set.Ioi (0 : ℝ),
                ‖Real.exp (x * t) * (t + a) * Real.exp (-(t + a) * ((n + 1 : ℕ) : ℝ))‖ =
              ∫ t in Set.Ioi (0 : ℝ),
                Real.exp (x * t) * (t + a) * Real.exp (-(t + a) * ((n + 1 : ℕ) : ℝ)) :=
            setIntegral_congr_fun measurableSet_Ioi fun t ht => Real.norm_of_nonneg (hnn t ht)
          rw [hnorm_eq, ← hterm_laplace n]
          have hneg : x - ((n + 1 : ℕ) : ℝ) = -(((n + 1 : ℕ) : ℝ) - x) := by ring
          have hsq : (x - ((n + 1 : ℕ) : ℝ)) ^ 2 = (((n + 1 : ℕ) : ℝ) - x) ^ 2 := by ring
          rw [hsq, hneg, div_neg, sub_neg_eq_add]
          have hge : -x ≤ ((n + 1 : ℕ) : ℝ) - x := by linarith [show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by positivity]
          gcongr
        have hsumm : Summable (fun n : ℕ =>
            Real.exp (-a * ((n + 1 : ℕ) : ℝ)) * (1 / (-x) ^ 2 + a / (-x))) := by
          have h1 : Summable (fun n : ℕ => (Real.exp (-a)) ^ n) :=
            summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
          refine (h1.mul_right (Real.exp (-a) * (1 / (-x) ^ 2 + a / (-x)))).congr fun n => ?_
          rw [← Real.exp_nat_mul]
          have hexp : Real.exp ((n : ℝ) * -a) * Real.exp (-a) = Real.exp (-a * ((n + 1 : ℕ) : ℝ)) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
          calc Real.exp ((n : ℝ) * -a) * (Real.exp (-a) * (1 / (-x) ^ 2 + a / (-x)))
              = (Real.exp ((n : ℝ) * -a) * Real.exp (-a)) * (1 / (-x) ^ 2 + a / (-x)) := by ring
            _ = Real.exp (-a * ((n + 1 : ℕ) : ℝ)) * (1 / (-x) ^ 2 + a / (-x)) := by rw [hexp]
        refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hle) ?_)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsumm]
        exact ENNReal.ofReal_lt_top
    rw [hswap]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have hta : 0 < t + a := by linarith [Set.mem_Ioi.mp ht]
    rw [tsum_mul_left]
    have hgeom : (∑' n : ℕ, Real.exp (-(t + a) * ((n + 1 : ℕ) : ℝ))) = (Real.exp (t + a) - 1)⁻¹ := by
      have hr : Real.exp (-(t + a)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hta)
      have h1 : (fun n : ℕ => Real.exp (-(t + a) * ((n + 1 : ℕ) : ℝ))) =
          fun n => Real.exp (-(t + a)) * (Real.exp (-(t + a))) ^ n := by
        ext n; rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; congr 1; ring
      rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr]
      have hexp : Real.exp (t + a) ≠ 0 := Real.exp_ne_zero _
      have hsub1 : Real.exp (t + a) - 1 ≠ 0 := (exp_sub_one_pos hta).ne'
      have hsub2 : 1 - (Real.exp (t + a))⁻¹ ≠ 0 := by
        rw [← Real.exp_neg]; exact (one_sub_exp_neg_pos hta).ne'
      rw [Real.exp_neg]
      field_simp [hexp, hsub1, hsub2]
    rw [hgeom, bernNeg_eq_of_ne hta.ne']
    ring
  have hbx : bernNeg a / x = -(∫ t in Set.Ioi (0 : ℝ), Real.exp (x * t) * bernNeg a) := by
    have h1 := integral_Ioi_exp_neg_mul hnx
    have heq : (fun t : ℝ => Real.exp (x * t) * bernNeg a) =
        fun t => bernNeg a * Real.exp (-(-x) * t) := by ext t; ring_nf
    rw [heq, integral_const_mul, h1]; field_simp [hx0]
  have h1x2 : 1 / x ^ 2 = ∫ t in Set.Ioi (0 : ℝ), Real.exp (x * t) * t := by
    have h1 := integral_Ioi_mul_exp_neg_mul hnx
    have heq : (fun t : ℝ => Real.exp (x * t) * t) =
        fun t => t * Real.exp (-(-x) * t) := by ext t; ring_nf
    rw [heq, h1]; ring
  have hint_b : IntegrableOn (fun t : ℝ => Real.exp (x * t) * bernNeg a) (Set.Ioi 0) volume := by
    have heq : (fun t : ℝ => Real.exp (x * t) * bernNeg a) =
        fun t => bernNeg a * Real.exp (x * t) := by ext t; ring
    rw [heq]; exact (integrableOn_exp_mul_Ioi hx_neg 0).const_mul _
  have hint_ba : IntegrableOn (fun t : ℝ => Real.exp (x * t) * bernNeg (t + a)) (Set.Ioi 0) volume := by
    refine (integrableOn_exp_mul_Ioi hx_neg 0).mono' ?_ ?_
    · have hm : Measurable (fun t : ℝ => bernNeg (t + a)) := by
        unfold bernNeg
        exact Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const) measurable_const
          ((by fun_prop : Measurable fun t : ℝ => t + a).div (by fun_prop))
      exact ((by fun_prop : Measurable fun t : ℝ => Real.exp (x * t)).mul hm).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hta : 0 ≤ t + a := by linarith [Set.mem_Ioi.mp ht]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (bernNeg_pos hta).le)]
      calc Real.exp (x * t) * bernNeg (t + a) ≤ Real.exp (x * t) * 1 :=
            mul_le_mul_of_nonneg_left (bernNeg_le_one hta) (Real.exp_pos _).le
        _ = Real.exp (x * t) := mul_one _
  have hint_t : IntegrableOn (fun t : ℝ => Real.exp (x * t) * t) (Set.Ioi 0) volume := by
    have heq : (fun t : ℝ => Real.exp (x * t) * t) = fun t => t * Real.exp (-(-x) * t) := by ext t; ring_nf
    rw [heq]
    have hhalf : IntegrableOn (fun t : ℝ => (2 / (-x)) * Real.exp (-((-x) / 2) * t)) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (by linarith : -((-x) / 2) < 0) 0).const_mul (2 / (-x))
    refine hhalf.mono' (by fun_prop : Continuous fun t : ℝ => t * Real.exp (-(-x) * t)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt ht) (Real.exp_pos _).le)]
    have hle : ((-x) / 2) * t ≤ Real.exp (((-x) / 2) * t) := by linarith [Real.add_one_le_exp (((-x) / 2) * t)]
    have hmul : t ≤ (2 / (-x)) * Real.exp (((-x) / 2) * t) := by
      have := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 / (-x) by positivity)
      convert this using 1; field_simp [hnx.ne']
    calc t * Real.exp (-(-x) * t) ≤ (2 / (-x)) * Real.exp (((-x) / 2) * t) * Real.exp (-(-x) * t) :=
          mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
      _ = (2 / (-x)) * Real.exp (-((-x) / 2) * t) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  constructor
  · rw [gvM_eq_series ha hx, hsum_eq, hbx, h1x2]
    refine mul_nonneg (sq_nonneg _) ?_
    have hcomb : (∫ t in Set.Ioi (0 : ℝ), Real.exp (x * t) * t) +
        -(∫ t in Set.Ioi (0 : ℝ), Real.exp (x * t) * bernNeg a) +
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (x * t) * bernNeg (t + a)) =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (x * t) * (bernPos (t + a) - bernPos a) := by
      have hsub1 : (∫ t in Set.Ioi (0 : ℝ), Real.exp (x * t) * t) -
          (∫ t in Set.Ioi (0 : ℝ), Real.exp (x * t) * bernNeg a) =
          ∫ t in Set.Ioi (0 : ℝ), (Real.exp (x * t) * t - Real.exp (x * t) * bernNeg a) :=
        (integral_sub hint_t hint_b).symm
      have hint_sub : IntegrableOn (fun t : ℝ => Real.exp (x * t) * t - Real.exp (x * t) * bernNeg a)
          (Set.Ioi 0) volume := hint_t.sub hint_b
      rw [← sub_eq_add_neg, hsub1, ← integral_add hint_sub hint_ba]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [bernPos_eq_add_bernNeg (t + a), bernPos_eq_add_bernNeg a]; ring
    rw [hcomb]
    refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have hle : bernPos a ≤ bernPos (t + a) :=
      (bernPos_strictMonoOn (Set.mem_Ici.mpr ha.le) (Set.mem_Ici.mpr (by linarith)) (by linarith)).le
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hle)
  · rw [gvm_eq_series ha hx, hsum_eq, hbx]
    refine mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ?_
    have hcomb : -(∫ t in Set.Ioi (0 : ℝ), Real.exp (x * t) * bernNeg a) +
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (x * t) * bernNeg (t + a)) =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (x * t) * (bernNeg (t + a) - bernNeg a) := by
      rw [add_comm, ← sub_eq_add_neg, ← integral_sub hint_ba hint_b]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
    rw [hcomb]
    refine setIntegral_nonpos measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have hle : bernNeg (t + a) ≤ bernNeg a :=
      (bernNeg_strictAntiOn (Set.mem_Ici.mpr ha.le) (Set.mem_Ici.mpr (by linarith)) (by linarith)).le
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hle)

/-! ### 4B. Euler Cotangent Identity & Global Positivity (`gvm a x ≤ e^{-a x} 1_{[0,∞)}(x) ≤ gvM a x`) -/

private lemma summable_inv_sq_add_nat (x : ℝ) (hx : ∀ n : ℤ, x ≠ (n : ℝ)) :
    Summable (fun n : ℕ => (1 : ℝ) / (x + (n : ℝ)) ^ 2) := by
  have hp : Summable (fun n : ℕ => (4 : ℝ) * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 4
  refine Summable.of_norm_bounded_eventually hp ?_
  set N : ℕ := Nat.ceil (2 * |x|) + 1
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnN : 2 * |x| + 1 ≤ (n : ℝ) := by
    have h1 : (Nat.ceil (2 * |x|) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [Nat.le_ceil (2 * |x|)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [abs_nonneg x]
  have hge : (n : ℝ) / 2 ≤ x + (n : ℝ) := by linarith [neg_abs_le x]
  rw [Real.norm_of_nonneg (by positivity)]
  have hsq : ((n : ℝ) / 2) ^ 2 ≤ (x + (n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hge 2
  calc (1 : ℝ) / (x + (n : ℝ)) ^ 2
      ≤ 1 / ((n : ℝ) / 2) ^ 2 := one_div_le_one_div_of_le (by positivity) hsq
    _ = 4 * (1 / (n : ℝ) ^ 2) := by field_simp [hn_pos.ne']; ring

private lemma summable_inv_sq_sub_nat (x : ℝ) (hx : ∀ n : ℤ, x ≠ (n : ℝ)) :
    Summable (fun n : ℕ => (1 : ℝ) / (x - ((n + 1 : ℕ) : ℝ)) ^ 2) := by
  have hx' : ∀ k : ℤ, (1 - x) ≠ (k : ℝ) := fun k hk =>
    hx (1 - k) (by push_cast; linarith)
  refine (summable_inv_sq_add_nat (1 - x) hx').congr fun n => ?_
  congr 1; push_cast; ring

private lemma summable_inv_sq_int (x : ℝ) (hx : ∀ n : ℤ, x ≠ (n : ℝ)) :
    Summable (fun n : ℤ => (1 : ℝ) / (x + (n : ℝ)) ^ 2) := by
  have hpos := summable_inv_sq_add_nat x hx
  have hneg := summable_inv_sq_sub_nat x hx
  refine summable_of_sum_le (fun _ => by positivity) (c := (∑' j : ℕ, (1 : ℝ) / (x + (j : ℝ)) ^ 2) +
      (∑' n : ℕ, (1 : ℝ) / (x - ((n + 1 : ℕ) : ℝ)) ^ 2)) fun F => ?_
  set Fp := F.filter (fun k : ℤ => 0 ≤ k)
  set Fn := F.filter (fun k : ℤ => ¬ (0 ≤ k))
  have hdisj : Disjoint Fp Fn := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hun : F = Fp ∪ Fn := by
    ext k; simp only [Fp, Fn, Finset.mem_union, Finset.mem_filter]; tauto
  rw [hun, Finset.sum_union hdisj]
  have hp_le : ∑ k ∈ Fp, (1 : ℝ) / (x + (k : ℝ)) ^ 2 ≤ ∑' j : ℕ, (1 : ℝ) / (x + (j : ℝ)) ^ 2 := by
    have heq : ∑ k ∈ Fp, (1 : ℝ) / (x + (k : ℝ)) ^ 2 =
        ∑ j ∈ Fp.image Int.toNat, (1 : ℝ) / (x + (j : ℝ)) ^ 2 := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 : 0 ≤ k := (Finset.mem_filter.mp hk).2
        have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk0
        rw [hcast]
      · intro a ha b hb hab
        have ha0 := (Finset.mem_filter.mp ha).2
        have hb0 := (Finset.mem_filter.mp hb).2
        omega
    rw [heq]
    exact hpos.sum_le_tsum _ (fun _ _ => by positivity)
  have hn_le : ∑ k ∈ Fn, (1 : ℝ) / (x + (k : ℝ)) ^ 2 ≤
      ∑' n : ℕ, (1 : ℝ) / (x - ((n + 1 : ℕ) : ℝ)) ^ 2 := by
    have heq : ∑ k ∈ Fn, (1 : ℝ) / (x + (k : ℝ)) ^ 2 =
        ∑ n ∈ Fn.image (fun k : ℤ => (-1 - k).toNat), (1 : ℝ) / (x - ((n + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 : k < 0 := not_le.mp (Finset.mem_filter.mp hk).2
        have hcast : ((((-1 - k).toNat + 1 : ℕ) : ℝ)) = -(k : ℝ) := by
          have : (((-1 - k).toNat + 1 : ℕ) : ℤ) = -k := by omega
          exact_mod_cast this
        rw [hcast, sub_neg_eq_add]
      · intro a ha b hb hab
        have ha0 : a < 0 := not_le.mp (Finset.mem_filter.mp ha).2
        have hb0 : b < 0 := not_le.mp (Finset.mem_filter.mp hb).2
        dsimp only at hab
        omega
    rw [heq]
    exact hneg.sum_le_tsum _ (fun _ _ => by positivity)
  linarith

/-- Euler's partial-fraction identity for `(π / sin(π x))²` split into `n ≤ 0` and `n ≥ 1`,
    derived directly from Mathlib's `iteratedDerivWithin_cot_pi_mul_eq_mul_tsum_div_pow`. -/
lemma tsum_inv_sq_split {x : ℝ} (hx : ∀ n : ℤ, x ≠ (n : ℝ)) :
    Summable (fun j : ℕ => (1 : ℝ) / (x + (j : ℝ)) ^ 2) ∧
    Summable (fun n : ℕ => (1 : ℝ) / (x - ((n + 1 : ℕ) : ℝ)) ^ 2) ∧
    (Real.pi / Real.sin (Real.pi * x)) ^ 2 =
      (∑' j : ℕ, (1 : ℝ) / (x + (j : ℝ)) ^ 2) +
      (∑' n : ℕ, (1 : ℝ) / (x - ((n + 1 : ℕ) : ℝ)) ^ 2) := by
  have hpos := summable_inv_sq_add_nat x hx
  have hneg := summable_inv_sq_sub_nat x hx
  have hint := summable_inv_sq_int x hx
  refine ⟨hpos, hneg, ?_⟩
  let z : ℕ → ℂ := fun m => (x : ℂ) + ((1 / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * I
  have hzm : ∀ m : ℕ, z m ∈ UpperHalfPlane.upperHalfPlaneSet := fun m => by
    show 0 < (z m).im
    simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
    exact one_div_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos m))
  have hsin_zm : ∀ m : ℕ, Complex.sin ((Real.pi : ℂ) * z m) ≠ 0 := fun m h0 => by
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h0
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hz_eq : z m = (k : ℂ) := mul_left_cancel₀ hpi (by rw [hk]; ring)
    have him := congrArg Complex.im hz_eq
    have him_pos : 0 < (z m).im := hzm m
    simp at him; linarith
  have hEq_m : ∀ m : ℕ,
      ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z m)) ^ 2 =
        ∑' n : ℤ, (1 : ℂ) / (z m + (n : ℂ)) ^ 2 := fun m => by
    have hcot := iteratedDerivWithin_cot_pi_mul_eq_mul_tsum_div_pow (k := 1) (le_refl 1) (hzm m)
    rw [iteratedDerivWithin_one] at hcot
    have hderiv_cot : HasDerivAt (fun w : ℂ => (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * w))
        (-((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z m)) ^ 2) (z m) := by
      have harg : HasDerivAt (fun w : ℂ => (Real.pi : ℂ) * w) (Real.pi : ℂ) (z m) := by
        simpa using (hasDerivAt_id (z m)).const_mul (Real.pi : ℂ)
      have hcos : HasDerivAt (fun w : ℂ => Complex.cos ((Real.pi : ℂ) * w))
          (-Complex.sin ((Real.pi : ℂ) * z m) * (Real.pi : ℂ)) (z m) :=
        (Complex.hasDerivAt_cos ((Real.pi : ℂ) * z m)).comp (z m) harg
      have hsin : HasDerivAt (fun w : ℂ => Complex.sin ((Real.pi : ℂ) * w))
          (Complex.cos ((Real.pi : ℂ) * z m) * (Real.pi : ℂ)) (z m) :=
        (Complex.hasDerivAt_sin ((Real.pi : ℂ) * z m)).comp (z m) harg
      have hdiv := hcos.div hsin (hsin_zm m)
      have hmul : HasDerivAt (fun w : ℂ => (Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * w) /
            Complex.sin ((Real.pi : ℂ) * w)))
          ((Real.pi : ℂ) * ((-Complex.sin ((Real.pi : ℂ) * z m) * (Real.pi : ℂ) *
              Complex.sin ((Real.pi : ℂ) * z m) -
            Complex.cos ((Real.pi : ℂ) * z m) * (Complex.cos ((Real.pi : ℂ) * z m) * (Real.pi : ℂ))) /
            Complex.sin ((Real.pi : ℂ) * z m) ^ 2)) (z m) :=
        hdiv.const_mul (Real.pi : ℂ)
      have hfun : (fun w : ℂ => (Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * w) /
            Complex.sin ((Real.pi : ℂ) * w))) =
          fun w : ℂ => (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * w) := by
        ext w; rw [Complex.cot]
      rw [hfun] at hmul
      convert hmul using 1
      have hsq1 : Complex.sin ((Real.pi : ℂ) * z m) ^ 2 + Complex.cos ((Real.pi : ℂ) * z m) ^ 2 = 1 :=
        Complex.sin_sq_add_cos_sq _
      rw [div_pow, ← neg_div, ← mul_div_assoc]
      congr 1
      linear_combination (Real.pi : ℂ) ^ 2 * hsq1
    rw [hderiv_cot.hasDerivWithinAt.derivWithin (UpperHalfPlane.isOpen_upperHalfPlaneSet.uniqueDiffOn _ (hzm m))] at hcot
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one, neg_mul, one_mul,
      show (1 + 1 : ℕ) = 2 by rfl] at hcot
    exact neg_inj.mp hcot
  -- Take `m → ∞`
  have hz_tend : Tendsto z atTop (𝓝 (x : ℂ)) := by
    have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun m => by push_cast; rfl
    have h0C : Tendsto (fun m : ℕ => (((1 / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * I)) atTop (𝓝 (0 * I)) :=
      (Complex.continuous_ofReal.tendsto 0 |>.comp h0).mul_const I
    simpa [z] using (tendsto_const_nhds (x := (x : ℂ))).add h0C
  have hsin_x : Real.sin (Real.pi * x) ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h0
    have hxeq : x = (k : ℝ) := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    exact hx k hxeq
  have hsin_xC : Complex.sin ((Real.pi : ℂ) * (x : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin]; exact_mod_cast hsin_x
  have hLHS : Tendsto (fun m : ℕ => ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z m)) ^ 2)
      atTop (𝓝 (((Real.pi / Real.sin (Real.pi * x)) ^ 2 : ℝ) : ℂ)) := by
    have hc : ContinuousAt (fun w : ℂ => ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * w)) ^ 2) (x : ℂ) := by
      have h1 : ContinuousAt (fun w : ℂ => Complex.sin ((Real.pi : ℂ) * w)) (x : ℂ) := by fun_prop
      exact (continuousAt_const.div h1 hsin_xC).pow 2
    have h := hc.tendsto.comp hz_tend
    have hlim_eq : ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (x : ℂ))) ^ 2 =
        (((Real.pi / Real.sin (Real.pi * x)) ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sin]; push_cast; rfl
    rwa [hlim_eq] at h
  have hRHS : Tendsto (fun m : ℕ => ∑' n : ℤ, (1 : ℂ) / (z m + (n : ℂ)) ^ 2)
      atTop (𝓝 (∑' n : ℤ, ((1 / (x + (n : ℝ)) ^ 2 : ℝ) : ℂ))) := by
    refine tendsto_tsum_of_dominated_convergence hint (fun n => ?_) ?_
    · have hne : (x : ℂ) + (n : ℂ) ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp at this
        exact hx (-n) (by push_cast; linarith)
      have hc : ContinuousAt (fun w : ℂ => (1 : ℂ) / (w + (n : ℂ)) ^ 2) (x : ℂ) :=
        continuousAt_const.div ((continuousAt_id.add continuousAt_const).pow 2) (pow_ne_zero 2 hne)
      have h := hc.tendsto.comp hz_tend
      have hlim_eq : (1 : ℂ) / ((x : ℂ) + (n : ℂ)) ^ 2 = ((1 / (x + (n : ℝ)) ^ 2 : ℝ) : ℂ) := by
        push_cast; rfl
      rwa [hlim_eq] at h
    · refine Eventually.of_forall fun m n => ?_
      have hre : (z m + (n : ℂ)).re = x + (n : ℝ) := by simp [z]
      have hxn : x + (n : ℝ) ≠ 0 := fun h0 => hx (-n) (by push_cast; linarith)
      have hge : |x + (n : ℝ)| ≤ ‖z m + (n : ℂ)‖ := by
        rw [← hre]; exact Complex.abs_re_le_norm _
      rw [norm_div, norm_one, norm_pow]
      have hsq : (x + (n : ℝ)) ^ 2 ≤ ‖z m + (n : ℂ)‖ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hge 2
      exact one_div_le_one_div_of_le (sq_pos_of_ne_zero hxn) hsq
  have hEqC : (((Real.pi / Real.sin (Real.pi * x)) ^ 2 : ℝ) : ℂ) =
      ∑' n : ℤ, ((1 / (x + (n : ℝ)) ^ 2 : ℝ) : ℂ) :=
    tendsto_nhds_unique hLHS (hRHS.congr fun m => (hEq_m m).symm)
  rw [← Complex.ofReal_tsum] at hEqC
  have hEqR : (Real.pi / Real.sin (Real.pi * x)) ^ 2 = ∑' n : ℤ, (1 : ℝ) / (x + (n : ℝ)) ^ 2 :=
    Complex.ofReal_injective hEqC
  rw [hEqR]
  have hpos1 : Summable (fun n : ℕ => (1 : ℝ) / (x + ((n + 1 : ℕ) : ℝ)) ^ 2) :=
    (summable_nat_add_iff 1).mpr hpos
  have hsplit := tsum_of_add_one_of_neg_add_one (f := fun n : ℤ => (1 : ℝ) / (x + (n : ℝ)) ^ 2)
    (by simpa using hpos1)
    (by
      refine hneg.congr fun n => ?_
      push_cast; ring_nf)
  have h0add : (∑' j : ℕ, (1 : ℝ) / (x + (j : ℝ)) ^ 2) =
      (1 : ℝ) / (x + ((0 : ℕ) : ℝ)) ^ 2 + ∑' n : ℕ, (1 : ℝ) / (x + ((n + 1 : ℕ) : ℝ)) ^ 2 :=
    hpos.tsum_eq_zero_add
  rw [hsplit, h0add]
  have hneg_eq : (∑' n : ℕ, (1 : ℝ) / (x + ((-(n + 1 : ℤ) : ℤ) : ℝ)) ^ 2) =
      ∑' n : ℕ, (1 : ℝ) / (x - ((n + 1 : ℕ) : ℝ)) ^ 2 := by
    congr 1; ext n; push_cast; ring_nf
  have hpos_eq : (∑' n : ℕ, (1 : ℝ) / (x + (((n : ℤ) + 1 : ℤ) : ℝ)) ^ 2) =
      ∑' n : ℕ, (1 : ℝ) / (x + ((n + 1 : ℕ) : ℝ)) ^ 2 := by
    simp
  simp only [Int.cast_zero, Nat.cast_zero] at *
  rw [hneg_eq, hpos_eq]; ring

/-- `gvM a x ≥ e^{-a x}` and `gvm a x ≤ e^{-a x}` for all `x > 0` (`x ∉ ℤ`), via exact Laplace
    integrals on `(0, a]` and `(0, ∞)` with `bernPos` / `bernNeg` monotonicity! -/
lemma gvM_ge_exp_and_gvm_le_exp_of_pos {a x : ℝ} (ha : 0 < a) (hx_pos : 0 < x)
    (hx : ∀ n : ℤ, x ≠ (n : ℝ)) :
    Real.exp (-a * x) ≤ gvM a x ∧ gvm a x ≤ Real.exp (-a * x) := by
  have hx0 : x ≠ 0 := hx_pos.ne'
  have hsin_x : Real.sin (Real.pi * x) ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h0
    exact hx k (mul_left_cancel₀ Real.pi_ne_zero (by linarith))
  obtain ⟨hsum_pos, hsum_neg, heuler⟩ := tsum_inv_sq_split hx
  -- Express `e^{-a x}` as `(sin(π x)/π)² * [e^{-a x} ∑_{j≥0} 1/(x+j)² + ∑_{n≥0} e^{-a x}/(x-(n+1))²]`
  have hexp_euler : Real.exp (-a * x) = (Real.sin (Real.pi * x) / Real.pi) ^ 2 *
      (Real.exp (-a * x) * (∑' j : ℕ, (1 : ℝ) / (x + (j : ℝ)) ^ 2) +
       ∑' n : ℕ, Real.exp (-a * x) / (x - ((n + 1 : ℕ) : ℝ)) ^ 2) := by
    have hmul : (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (Real.pi / Real.sin (Real.pi * x)) ^ 2 = 1 := by
      field_simp [Real.pi_ne_zero, hsin_x]
    have hrew : ∑' n : ℕ, Real.exp (-a * x) / (x - ((n + 1 : ℕ) : ℝ)) ^ 2 =
        Real.exp (-a * x) * ∑' n : ℕ, (1 : ℝ) / (x - ((n + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [← tsum_mul_left]; congr 1; ext n; ring
    rw [hrew, ← mul_add, ← heuler]
    calc Real.exp (-a * x) = 1 * Real.exp (-a * x) := (one_mul _).symm
      _ = ((Real.sin (Real.pi * x) / Real.pi) ^ 2 * (Real.pi / Real.sin (Real.pi * x)) ^ 2) *
            Real.exp (-a * x) := by rw [hmul]
      _ = _ := by ring
  -- 1. Elementary integrals on `Ioc 0 a` and `Ioi 0`
  have hIoc_exp : ∫ t in Set.Ioc (0 : ℝ) a, Real.exp (-t * x) = (1 - Real.exp (-a * x)) / x := by
    rw [← intervalIntegral.integral_of_le ha.le]
    have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => -Real.exp (-s * x) / x) (Real.exp (-t * x)) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => -s * x) (-x) t := by
        have h : HasDerivAt (fun s : ℝ => -s * x) (-1 * x) t := (hasDerivAt_neg t).mul_const x
        simpa using h
      have h2 := (Real.hasDerivAt_exp (-t * x)).comp t h1
      have h3 : HasDerivAt (fun s : ℝ => -Real.exp (-s * x) / x) (-(Real.exp (-t * x) * -x) / x) t :=
        (h2.neg).div_const x
      convert h3 using 1; field_simp [hx0]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((by fun_prop : Continuous fun t : ℝ => Real.exp (-t * x)).intervalIntegrable 0 a)
    rw [h]; simp only [neg_zero, zero_mul, Real.exp_zero]; ring
  have hIoi_exp : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(a + t) * x) = Real.exp (-a * x) / x := by
    have hrew : (fun t : ℝ => Real.exp (-(a + t) * x)) = fun t => Real.exp (-a * x) * Real.exp (-x * t) := by
      ext t; rw [← Real.exp_add]; congr 1; ring
    rw [hrew, integral_const_mul, integral_Ioi_exp_neg_mul hx_pos]; ring
  have h1x_split : 1 / x = (∫ t in Set.Ioc (0 : ℝ) a, Real.exp (-t * x)) +
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(a + t) * x)) := by
    rw [hIoc_exp, hIoi_exp]; field_simp [hx0]; ring
  have hIoc_mul : ∫ t in Set.Ioc (0 : ℝ) a, t * Real.exp (-t * x) =
      1 / x ^ 2 - Real.exp (-a * x) * (a / x + 1 / x ^ 2) := by
    have hsub := integral_Ioc_sub_exp (a := a) hx0
    rw [intervalIntegral.integral_of_le ha.le] at hsub
    have hint1 : IntegrableOn (fun t : ℝ => a * Real.exp (-t * x)) (Set.Ioc 0 a) volume :=
      (by fun_prop : Continuous fun t : ℝ => a * Real.exp (-t * x)).integrableOn_Ioc
    have hint2 : IntegrableOn (fun t : ℝ => (a - t) * Real.exp (-t * x)) (Set.Ioc 0 a) volume :=
      (by fun_prop : Continuous fun t : ℝ => (a - t) * Real.exp (-t * x)).integrableOn_Ioc
    have hrew : (fun t : ℝ => t * Real.exp (-t * x)) =
        fun t => a * Real.exp (-t * x) - (a - t) * Real.exp (-t * x) := by ext t; ring
    rw [hrew, integral_sub hint1 hint2, integral_const_mul, hIoc_exp, hsub]
    field_simp [hx0]; ring
  have hIoi_mul : ∫ t in Set.Ioi (0 : ℝ), (a + t) * Real.exp (-(a + t) * x) =
      Real.exp (-a * x) * (a / x + 1 / x ^ 2) := by
    have hrew : (fun t : ℝ => (a + t) * Real.exp (-(a + t) * x)) =
        fun t => Real.exp (-a * x) * (a * Real.exp (-x * t) + t * Real.exp (-x * t)) := by
      ext t
      have hexp : Real.exp (-(a + t) * x) = Real.exp (-a * x) * Real.exp (-x * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    have hi1 : IntegrableOn (fun t : ℝ => a * Real.exp (-x * t)) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx_pos) 0).const_mul a
    have hi2 : IntegrableOn (fun t : ℝ => t * Real.exp (-x * t)) (Set.Ioi 0) volume := by
      have hhalf : IntegrableOn (fun t : ℝ => (2 / x) * Real.exp (-(x / 2) * t)) (Set.Ioi 0) volume :=
        (integrableOn_exp_mul_Ioi (by linarith : -(x / 2) < 0) 0).const_mul (2 / x)
      refine hhalf.mono' (by fun_prop : Continuous fun t : ℝ => t * Real.exp (-x * t)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt ht) (Real.exp_pos _).le)]
      have hle : (x / 2) * t ≤ Real.exp ((x / 2) * t) := by linarith [Real.add_one_le_exp ((x / 2) * t)]
      have hmul : t ≤ (2 / x) * Real.exp ((x / 2) * t) := by
        have := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 / x by positivity)
        convert this using 1; field_simp [hx0]
      calc t * Real.exp (-x * t) ≤ (2 / x) * Real.exp ((x / 2) * t) * Real.exp (-x * t) :=
            mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
        _ = (2 / x) * Real.exp (-(x / 2) * t) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hrew, integral_const_mul, integral_add hi1 hi2, integral_const_mul,
      integral_Ioi_exp_neg_mul hx_pos, integral_Ioi_mul_exp_neg_mul hx_pos]
    ring
  have h1x2_split : 1 / x ^ 2 = (∫ t in Set.Ioc (0 : ℝ) a, t * Real.exp (-t * x)) +
      (∫ t in Set.Ioi (0 : ℝ), (a + t) * Real.exp (-(a + t) * x)) := by
    rw [hIoc_mul, hIoi_mul]; ring
  -- 2. Sum over `n ≥ 0` (`x - (n + 1)` terms) = `- ∫_{Ioc 0 a} e^{-t x} bernNeg(a - t) dt`
  let fn : ℕ → ℝ → ℝ := fun n t => Real.exp (-t * x) * (a - t) * Real.exp (-(a - t) * ((n + 1 : ℕ) : ℝ))
  have hfn_term : ∀ n : ℕ,
      Real.exp (-a * ((n + 1 : ℕ) : ℝ)) *
        (1 / (x - ((n + 1 : ℕ) : ℝ)) ^ 2 - a / (x - ((n + 1 : ℕ) : ℝ))) -
        Real.exp (-a * x) / (x - ((n + 1 : ℕ) : ℝ)) ^ 2 =
      - ∫ t in Set.Ioc (0 : ℝ) a, fn n t := by
    intro n
    set u : ℝ := x - ((n + 1 : ℕ) : ℝ)
    have hu : u ≠ 0 := fun h0 => by
      dsimp only [u] at h0
      exact hx ((n + 1 : ℕ) : ℤ) (by push_cast at h0 ⊢; linarith)
    have hsub := integral_Ioc_sub_exp (a := a) hu
    rw [intervalIntegral.integral_of_le ha.le] at hsub
    have hfn_eq : fn n = fun t => Real.exp (-a * ((n + 1 : ℕ) : ℝ)) * ((a - t) * Real.exp (-t * u)) := by
      ext t; dsimp only [fn, u]
      have hexp : Real.exp (-t * x) * Real.exp (-(a - t) * ((n + 1 : ℕ) : ℝ)) =
          Real.exp (-a * ((n + 1 : ℕ) : ℝ)) * Real.exp (-t * (x - ((n + 1 : ℕ) : ℝ))) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc Real.exp (-t * x) * (a - t) * Real.exp (-(a - t) * ((n + 1 : ℕ) : ℝ))
          = (a - t) * (Real.exp (-t * x) * Real.exp (-(a - t) * ((n + 1 : ℕ) : ℝ))) := by ring
        _ = (a - t) * (Real.exp (-a * ((n + 1 : ℕ) : ℝ)) * Real.exp (-t * (x - ((n + 1 : ℕ) : ℝ)))) := by
            rw [hexp]
        _ = _ := by ring
    rw [hfn_eq, integral_const_mul, hsub]
    have hexp_u : Real.exp (-a * ((n + 1 : ℕ) : ℝ)) * Real.exp (-a * u) = Real.exp (-a * x) := by
      rw [← Real.exp_add]; congr 1; dsimp only [u]; ring
    calc Real.exp (-a * ((n + 1 : ℕ) : ℝ)) * (1 / u ^ 2 - a / u) - Real.exp (-a * x) / u ^ 2
        = Real.exp (-a * ((n + 1 : ℕ) : ℝ)) * (1 / u ^ 2 - a / u) -
            (Real.exp (-a * ((n + 1 : ℕ) : ℝ)) * Real.exp (-a * u)) / u ^ 2 := by rw [hexp_u]
      _ = -(Real.exp (-a * ((n + 1 : ℕ) : ℝ)) * -(1 / u ^ 2 - a / u - Real.exp (-a * u) / u ^ 2)) := by ring
  have hfn_tsum_pt : ∀ t ∈ Set.Ioo (0 : ℝ) a,
      ∑' n : ℕ, fn n t = Real.exp (-t * x) * bernNeg (a - t) := by
    intro t ht
    have hat : 0 < a - t := sub_pos.mpr ht.2
    have hlt1 : Real.exp (-(a - t)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hat)
    have hgeom : ∑' n : ℕ, Real.exp (-(a - t) * ((n + 1 : ℕ) : ℝ)) = 1 / (Real.exp (a - t) - 1) := by
      have hrew : (fun n : ℕ => Real.exp (-(a - t) * ((n + 1 : ℕ) : ℝ))) =
          fun n => Real.exp (-(a - t)) * (Real.exp (-(a - t))) ^ n := by
        ext n; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hlt1]
      have h1 : 1 - Real.exp (-(a - t)) ≠ 0 := (one_sub_exp_neg_pos hat).ne'
      have h2 : Real.exp (a - t) - 1 ≠ 0 := (exp_sub_one_pos hat).ne'
      have hexp : Real.exp (a - t) * Real.exp (-(a - t)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      field_simp [h1, h2]
      linear_combination hexp
    dsimp only [fn]
    rw [tsum_mul_left, hgeom, bernNeg_eq_of_ne hat.ne']
    ring
  have hfn_lint_ne_top : ∑' n : ℕ, ∫⁻ t in Set.Ioc (0 : ℝ) a, ‖fn n t‖ₑ ≠ ⊤ := by
    have hrew : ∀ n : ℕ, ∫⁻ t in Set.Ioc (0 : ℝ) a, ‖fn n t‖ₑ =
        ∫⁻ t in Set.Ioc (0 : ℝ) a, ENNReal.ofReal (fn n t) := fun n => by
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      rw [← ofReal_norm, Real.norm_of_nonneg]
      dsimp only [fn]; exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr ht.2)) (Real.exp_pos _).le
    simp_rw [hrew]
    rw [← lintegral_tsum fun n => (by fun_prop : Continuous (fn n)).measurable.ennreal_ofReal.aemeasurable]
    have hae_Ioo : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) a)), t ∈ Set.Ioo (0 : ℝ) a := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      have hnull : volume ({a} : Set ℝ) = 0 := Real.volume_singleton
      have hcompl : ∀ᵐ t : ℝ, t ∉ ({a} : Set ℝ) := by
        rw [ae_iff]; simp [hnull]
      filter_upwards [hcompl] with t ht hIoc
      exact ⟨hIoc.1, lt_of_le_of_ne hIoc.2 ht⟩
    have hle_const : ∫⁻ t in Set.Ioc (0 : ℝ) a, ∑' n : ℕ, ENNReal.ofReal (fn n t) ≤
        ∫⁻ _t in Set.Ioc (0 : ℝ) a, (1 : ENNReal) := by
      refine lintegral_mono_ae ?_
      filter_upwards [hae_Ioo] with t ht
      have hnn : ∀ n : ℕ, 0 ≤ fn n t := fun n =>
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr ht.2.le)) (Real.exp_pos _).le
      have hsum_fn : Summable (fun n : ℕ => fn n t) := by
        have hat : 0 < a - t := sub_pos.mpr ht.2
        have h1 : Summable (fun n : ℕ => (Real.exp (-(a - t))) ^ n) :=
          summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hat))
        refine (h1.mul_left (Real.exp (-t * x) * (a - t) * Real.exp (-(a - t)))).congr fun n => ?_
        dsimp only [fn]; rw [← Real.exp_nat_mul]
        have hexp : Real.exp (-(a - t)) * Real.exp ((n : ℝ) * -(a - t)) =
            Real.exp (-(a - t) * ((n + 1 : ℕ) : ℝ)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        calc Real.exp (-t * x) * (a - t) * Real.exp (-(a - t)) * Real.exp ((n : ℝ) * -(a - t))
            = Real.exp (-t * x) * (a - t) * (Real.exp (-(a - t)) * Real.exp ((n : ℝ) * -(a - t))) := by ring
          _ = _ := by rw [hexp]
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum_fn, hfn_tsum_pt t ht]
      have hle1 : Real.exp (-t * x) * bernNeg (a - t) ≤ 1 := by
        have he1 : Real.exp (-t * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
        have hb1 : bernNeg (a - t) ≤ 1 := (bernNeg_lt_one (sub_pos.mpr ht.2)).le
        have hb0 : 0 ≤ bernNeg (a - t) := (bernNeg_pos (sub_pos.mpr ht.2).le).le
        nlinarith [Real.exp_pos (-t * x)]
      exact (ENNReal.ofReal_le_ofReal hle1).trans (by simp)
    refine ne_top_of_le_ne_top ?_ hle_const
    rw [setLIntegral_const, one_mul, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hSum1 : ∑' n : ℕ, (Real.exp (-a * ((n + 1 : ℕ) : ℝ)) *
        (1 / (x - ((n + 1 : ℕ) : ℝ)) ^ 2 - a / (x - ((n + 1 : ℕ) : ℝ))) -
        Real.exp (-a * x) / (x - ((n + 1 : ℕ) : ℝ)) ^ 2) =
      - ∫ t in Set.Ioc (0 : ℝ) a, Real.exp (-t * x) * bernNeg (a - t) := by
    simp_rw [hfn_term]
    rw [tsum_neg, ← MeasureTheory.integral_tsum (fun n => (by fun_prop : Continuous (fn n)).aestronglyMeasurable)
      hfn_lint_ne_top]
    congr 1
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hnull : volume ({a} : Set ℝ) = 0 := Real.volume_singleton
    have hcompl : ∀ᵐ t : ℝ, t ∉ ({a} : Set ℝ) := by rw [ae_iff]; simpa using hnull
    filter_upwards [hcompl] with t ht hIoc
    exact hfn_tsum_pt t ⟨hIoc.1, lt_of_le_of_ne hIoc.2 ht⟩
  -- 3. Sum over `j ≥ 0` (`x + j` terms) = `∫_{Ioi 0} e^{-(a + t) x} bernPos t dt`
  let gj : ℕ → ℝ → ℝ := fun j t => Real.exp (-(a + t) * x) * t * Real.exp (-t * (j : ℝ))
  have hgj_term : ∀ j : ℕ,
      Real.exp (-a * x) * (1 / (x + (j : ℝ)) ^ 2) = ∫ t in Set.Ioi (0 : ℝ), gj j t := fun j => by
    have hxj : 0 < x + (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hrew : gj j = fun t => Real.exp (-a * x) * (t * Real.exp (-(x + (j : ℝ)) * t)) := by
      ext t; dsimp only [gj]
      have hexp : Real.exp (-(a + t) * x) * Real.exp (-t * (j : ℝ)) =
          Real.exp (-a * x) * Real.exp (-(x + (j : ℝ)) * t) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc Real.exp (-(a + t) * x) * t * Real.exp (-t * (j : ℝ))
          = t * (Real.exp (-(a + t) * x) * Real.exp (-t * (j : ℝ))) := by ring
        _ = t * (Real.exp (-a * x) * Real.exp (-(x + (j : ℝ)) * t)) := by rw [hexp]
        _ = _ := by ring
    rw [hrew, integral_const_mul, integral_Ioi_mul_exp_neg_mul hxj]
  have hgj_tsum_pt : ∀ t ∈ Set.Ioi (0 : ℝ),
      ∑' j : ℕ, gj j t = Real.exp (-(a + t) * x) * bernPos t := fun t ht => by
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have hlt1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht0)
    have hgeom : ∑' j : ℕ, Real.exp (-t * (j : ℝ)) = 1 / (1 - Real.exp (-t)) := by
      have hrew : (fun j : ℕ => Real.exp (-t * (j : ℝ))) = fun j => (Real.exp (-t)) ^ j := by
        ext j; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hrew, tsum_geometric_of_lt_one (Real.exp_pos _).le hlt1, one_div]
    dsimp only [gj]
    rw [tsum_mul_left, hgeom, bernPos_eq_of_ne ht0.ne']
    ring
  have hint_Ioi_bernPos : IntegrableOn (fun t : ℝ => Real.exp (-(a + t) * x) * bernPos t) (Set.Ioi 0) volume := by
    have hdom : IntegrableOn (fun t : ℝ => Real.exp (-a * x) * ((t + 1) * Real.exp (-x * t))) (Set.Ioi 0) volume := by
      have h1 : IntegrableOn (fun t : ℝ => t * Real.exp (-x * t)) (Set.Ioi 0) volume := by
        have hhalf : IntegrableOn (fun t : ℝ => (2 / x) * Real.exp (-(x / 2) * t)) (Set.Ioi 0) volume :=
          (integrableOn_exp_mul_Ioi (by linarith : -(x / 2) < 0) 0).const_mul (2 / x)
        refine hhalf.mono' (by fun_prop : Continuous fun t : ℝ => t * Real.exp (-x * t)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt ht) (Real.exp_pos _).le)]
        have hle : (x / 2) * t ≤ Real.exp ((x / 2) * t) := by linarith [Real.add_one_le_exp ((x / 2) * t)]
        have hmul : t ≤ (2 / x) * Real.exp ((x / 2) * t) := by
          have := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 / x by positivity)
          convert this using 1; field_simp [hx0]
        calc t * Real.exp (-x * t) ≤ (2 / x) * Real.exp ((x / 2) * t) * Real.exp (-x * t) :=
              mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
          _ = (2 / x) * Real.exp (-(x / 2) * t) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have h2 : IntegrableOn (fun t : ℝ => Real.exp (-x * t)) (Set.Ioi 0) volume :=
        integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx_pos) 0
      have h12 : IntegrableOn (fun t : ℝ => Real.exp (-a * x) * (t * Real.exp (-x * t) + Real.exp (-x * t)))
          (Set.Ioi 0) volume := (h1.add h2).const_mul (Real.exp (-a * x))
      refine h12.congr_fun (fun t _ => by ring) measurableSet_Ioi
    refine hdom.mono' ?_ ?_
    · have hm : Measurable (fun t : ℝ => Real.exp (-(a + t) * x) * (t / (1 - Real.exp (-t)))) :=
        (by fun_prop : Continuous fun t : ℝ => Real.exp (-(a + t) * x)).measurable.mul
          (measurable_id.div (by fun_prop : Continuous fun t : ℝ => 1 - Real.exp (-t)).measurable)
      refine hm.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [bernPos_eq_of_ne (Set.mem_Ioi.mp ht).ne']
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := Set.mem_Ioi.mp ht
      have hbp_le : bernPos t ≤ t + 1 := by
        rw [bernPos_eq_add_bernNeg t]; linarith [bernNeg_lt_one ht0]
      have hbp_pos : 0 < bernPos t := lt_trans zero_lt_one (one_lt_bernPos ht0)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hbp_pos.le)]
      have hexp : Real.exp (-(a + t) * x) = Real.exp (-a * x) * Real.exp (-x * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]
      calc Real.exp (-a * x) * Real.exp (-x * t) * bernPos t
          ≤ Real.exp (-a * x) * Real.exp (-x * t) * (t + 1) :=
            mul_le_mul_of_nonneg_left hbp_le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        _ = Real.exp (-a * x) * ((t + 1) * Real.exp (-x * t)) := by ring
  have hgj_lint_ne_top : ∑' j : ℕ, ∫⁻ t in Set.Ioi (0 : ℝ), ‖gj j t‖ₑ ≠ ⊤ := by
    have hrew : ∀ j : ℕ, ∫⁻ t in Set.Ioi (0 : ℝ), ‖gj j t‖ₑ =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (gj j t) := fun j => by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [← ofReal_norm, Real.norm_of_nonneg]
      dsimp only [gj]; exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (le_of_lt ht)) (Real.exp_pos _).le
    simp_rw [hrew]
    rw [← lintegral_tsum fun j => (by fun_prop : Continuous (gj j)).measurable.ennreal_ofReal.aemeasurable]
    have hcongr : ∫⁻ t in Set.Ioi (0 : ℝ), ∑' j : ℕ, ENNReal.ofReal (gj j t) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ‖Real.exp (-(a + t) * x) * bernPos t‖ₑ := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := Set.mem_Ioi.mp ht
      have hnn : ∀ j : ℕ, 0 ≤ gj j t := fun j =>
        mul_nonneg (mul_nonneg (Real.exp_pos _).le ht0.le) (Real.exp_pos _).le
      have hsum_gj : Summable (fun j : ℕ => gj j t) := by
        have h1 : Summable (fun j : ℕ => (Real.exp (-t)) ^ j) :=
          summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht0))
        refine (h1.mul_left (Real.exp (-(a + t) * x) * t)).congr fun j => ?_
        dsimp only [gj]; rw [← Real.exp_nat_mul]; congr 2; ring
      have hbp_pos : 0 < bernPos t := lt_trans zero_lt_one (one_lt_bernPos ht0)
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum_gj, hgj_tsum_pt t ht,
        ← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hbp_pos.le)]
    rw [hcongr]
    exact hint_Ioi_bernPos.hasFiniteIntegral.ne
  have hSum2 : Real.exp (-a * x) * (∑' j : ℕ, (1 : ℝ) / (x + (j : ℝ)) ^ 2) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(a + t) * x) * bernPos t := by
    rw [← tsum_mul_left]
    simp_rw [hgj_term]
    rw [← MeasureTheory.integral_tsum (fun j => (by fun_prop : Continuous (gj j)).aestronglyMeasurable)
      hgj_lint_ne_top]
    exact setIntegral_congr_fun measurableSet_Ioi hgj_tsum_pt
  -- Integrability helpers on `Ioc 0 a` and `Ioi 0`
  have hint_Ioc_1 : IntegrableOn (fun t : ℝ => Real.exp (-t * x)) (Set.Ioc 0 a) volume :=
    (by fun_prop : Continuous fun t : ℝ => Real.exp (-t * x)).integrableOn_Ioc
  have hint_Ioc_t : IntegrableOn (fun t : ℝ => t * Real.exp (-t * x)) (Set.Ioc 0 a) volume :=
    (by fun_prop : Continuous fun t : ℝ => t * Real.exp (-t * x)).integrableOn_Ioc
  have hint_Ioc_b : IntegrableOn (fun t : ℝ => Real.exp (-t * x) * bernNeg (a - t)) (Set.Ioc 0 a) volume := by
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono' ?_ ?_
    · have hm : Measurable (fun t : ℝ => Real.exp (-t * x) * ((a - t) / (Real.exp (a - t) - 1))) :=
        (by fun_prop : Continuous fun t : ℝ => Real.exp (-t * x)).measurable.mul
          ((by fun_prop : Continuous fun t : ℝ => a - t).measurable.div
            (by fun_prop : Continuous fun t : ℝ => Real.exp (a - t) - 1).measurable)
      refine hm.aestronglyMeasurable.congr ?_
      have hnull : volume ({a} : Set ℝ) = 0 := Real.volume_singleton
      have hcompl : ∀ᵐ t : ℝ, t ∉ ({a} : Set ℝ) := by rw [ae_iff]; simp [hnull]
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hcompl] with t ht hIoc
      rw [bernNeg_eq_of_ne (sub_pos.mpr (lt_of_le_of_ne hIoc.2 ht)).ne']
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hnn : 0 ≤ bernNeg (a - t) := (bernNeg_pos (sub_nonneg.mpr ht.2)).le
      have hle1 : bernNeg (a - t) ≤ 1 := by
        rcases eq_or_lt_of_le (sub_nonneg.mpr ht.2) with heq | hpos
        · rw [← heq]; simp [bernNeg]
        · exact (bernNeg_lt_one hpos).le
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn)]
      have he1 : Real.exp (-t * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
      nlinarith [Real.exp_pos (-t * x)]
  have hint_Ioi_1 : IntegrableOn (fun t : ℝ => Real.exp (-(a + t) * x)) (Set.Ioi 0) volume := by
    have hrew : (fun t : ℝ => Real.exp (-(a + t) * x)) = fun t => Real.exp (-a * x) * Real.exp (-x * t) := by
      ext t; rw [← Real.exp_add]; congr 1; ring
    rw [hrew]
    exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx_pos) 0).const_mul _
  have hint_Ioi_at : IntegrableOn (fun t : ℝ => (a + t) * Real.exp (-(a + t) * x)) (Set.Ioi 0) volume := by
    have hdom : IntegrableOn (fun t : ℝ => Real.exp (-a * x) * (a * Real.exp (-x * t) + t * Real.exp (-x * t)))
        (Set.Ioi 0) volume := by
      have hi1 : IntegrableOn (fun t : ℝ => a * Real.exp (-x * t)) (Set.Ioi 0) volume :=
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx_pos) 0).const_mul a
      have hi2 : IntegrableOn (fun t : ℝ => t * Real.exp (-x * t)) (Set.Ioi 0) volume := by
        have hhalf : IntegrableOn (fun t : ℝ => (2 / x) * Real.exp (-(x / 2) * t)) (Set.Ioi 0) volume :=
          (integrableOn_exp_mul_Ioi (by linarith : -(x / 2) < 0) 0).const_mul (2 / x)
        refine hhalf.mono' (by fun_prop : Continuous fun t : ℝ => t * Real.exp (-x * t)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt ht) (Real.exp_pos _).le)]
        have hle : (x / 2) * t ≤ Real.exp ((x / 2) * t) := by linarith [Real.add_one_le_exp ((x / 2) * t)]
        have hmul : t ≤ (2 / x) * Real.exp ((x / 2) * t) := by
          have := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 / x by positivity)
          convert this using 1; field_simp [hx0]
        calc t * Real.exp (-x * t) ≤ (2 / x) * Real.exp ((x / 2) * t) * Real.exp (-x * t) :=
              mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
          _ = (2 / x) * Real.exp (-(x / 2) * t) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      exact (hi1.add hi2).const_mul _
    refine hdom.congr_fun (fun t _ => ?_) measurableSet_Ioi
    have hexp : Real.exp (-(a + t) * x) = Real.exp (-a * x) * Real.exp (-x * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  -- Summability of the series in `gvM_eq_series` so we can subtract termwise
  have hsum_gv : Summable (fun n : ℕ => Real.exp (-a * ((n + 1 : ℕ) : ℝ)) *
      (1 / (x - ((n + 1 : ℕ) : ℝ)) ^ 2 - a / (x - ((n + 1 : ℕ) : ℝ)))) := by
    have hgeom : Summable (fun n : ℕ => (1 + a) * Real.exp (-a) * (Real.exp (-a)) ^ n) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))).mul_left _
    refine Summable.of_norm_bounded_eventually hgeom ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop (Nat.ceil x + 1)] with n hn
    have hge1 : 1 ≤ ((n + 1 : ℕ) : ℝ) - x := by
      have h1 : (Nat.ceil x : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      have h2 : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
      push_cast; linarith
    have habs : 1 ≤ |x - ((n + 1 : ℕ) : ℝ)| := by
      rw [abs_sub_comm, abs_of_pos (by linarith)]; exact hge1
    have hsq1 : (1 : ℝ) / (x - ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_ne_zero (by linarith))]
      nlinarith [sq_abs (x - ((n + 1 : ℕ) : ℝ))]
    have hinv1 : 1 / |x - ((n + 1 : ℕ) : ℝ)| ≤ 1 := by
      rw [div_le_one (by linarith)]; exact habs
    have hbr : |1 / (x - ((n + 1 : ℕ) : ℝ)) ^ 2 - a / (x - ((n + 1 : ℕ) : ℝ))| ≤ 1 + a := by
      calc |1 / (x - ((n + 1 : ℕ) : ℝ)) ^ 2 - a / (x - ((n + 1 : ℕ) : ℝ))|
          ≤ |1 / (x - ((n + 1 : ℕ) : ℝ)) ^ 2| + |a / (x - ((n + 1 : ℕ) : ℝ))| := abs_sub _ _
        _ = 1 / (x - ((n + 1 : ℕ) : ℝ)) ^ 2 + a * (1 / |x - ((n + 1 : ℕ) : ℝ)|) := by
            rw [abs_of_nonneg (by positivity), abs_div, abs_of_pos ha, mul_one_div]
        _ ≤ 1 + a * 1 := add_le_add hsq1 (mul_le_mul_of_nonneg_left hinv1 ha.le)
        _ = 1 + a := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-a * ((n + 1 : ℕ) : ℝ)) = Real.exp (-a) * (Real.exp (-a)) ^ n := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [hexp]
    calc Real.exp (-a) * (Real.exp (-a)) ^ n *
          |1 / (x - ((n + 1 : ℕ) : ℝ)) ^ 2 - a / (x - ((n + 1 : ℕ) : ℝ))|
        ≤ Real.exp (-a) * (Real.exp (-a)) ^ n * (1 + a) :=
          mul_le_mul_of_nonneg_left hbr (by positivity)
      _ = (1 + a) * Real.exp (-a) * (Real.exp (-a)) ^ n := by ring
  have hsum_sub : (∑' n : ℕ, Real.exp (-a * ((n + 1 : ℕ) : ℝ)) *
        (1 / (x - ((n + 1 : ℕ) : ℝ)) ^ 2 - a / (x - ((n + 1 : ℕ) : ℝ)))) -
      (∑' n : ℕ, Real.exp (-a * x) / (x - ((n + 1 : ℕ) : ℝ)) ^ 2) =
      - ∫ t in Set.Ioc (0 : ℝ) a, Real.exp (-t * x) * bernNeg (a - t) := by
    have h2 : Summable (fun n : ℕ => Real.exp (-a * x) / (x - ((n + 1 : ℕ) : ℝ)) ^ 2) :=
      (hsum_neg.mul_left (Real.exp (-a * x))).congr fun n => by ring
    rw [← hsum_gv.tsum_sub h2, hSum1]
  -- 4. Conclude `gvM a x - e^{-a x} ≥ 0` and `gvm a x - e^{-a x} ≤ 0`!
  constructor
  · rw [← sub_nonneg, gvM_eq_series ha hx, hexp_euler, ← mul_sub]
    refine mul_nonneg (sq_nonneg _) ?_
    have hbr : 1 / x ^ 2 + bernNeg a / x +
        (∑' n : ℕ, Real.exp (-a * ((n + 1 : ℕ) : ℝ)) *
          (1 / (x - ((n + 1 : ℕ) : ℝ)) ^ 2 - a / (x - ((n + 1 : ℕ) : ℝ)))) -
        (Real.exp (-a * x) * (∑' j : ℕ, (1 : ℝ) / (x + (j : ℝ)) ^ 2) +
          ∑' n : ℕ, Real.exp (-a * x) / (x - ((n + 1 : ℕ) : ℝ)) ^ 2) =
        (∫ t in Set.Ioc (0 : ℝ) a, Real.exp (-t * x) * (bernPos a - bernPos (a - t))) +
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(a + t) * x) * (bernPos a - bernNeg t)) := by
      have hrearr : 1 / x ^ 2 + bernNeg a / x +
          (∑' n : ℕ, Real.exp (-a * ((n + 1 : ℕ) : ℝ)) *
            (1 / (x - ((n + 1 : ℕ) : ℝ)) ^ 2 - a / (x - ((n + 1 : ℕ) : ℝ)))) -
          (Real.exp (-a * x) * (∑' j : ℕ, (1 : ℝ) / (x + (j : ℝ)) ^ 2) +
            ∑' n : ℕ, Real.exp (-a * x) / (x - ((n + 1 : ℕ) : ℝ)) ^ 2) =
          1 / x ^ 2 + bernNeg a * (1 / x) +
          ((∑' n : ℕ, Real.exp (-a * ((n + 1 : ℕ) : ℝ)) *
            (1 / (x - ((n + 1 : ℕ) : ℝ)) ^ 2 - a / (x - ((n + 1 : ℕ) : ℝ)))) -
            ∑' n : ℕ, Real.exp (-a * x) / (x - ((n + 1 : ℕ) : ℝ)) ^ 2) -
          Real.exp (-a * x) * (∑' j : ℕ, (1 : ℝ) / (x + (j : ℝ)) ^ 2) := by ring
      rw [hrearr, h1x2_split, h1x_split, hSum2, hsum_sub]
      have hIoc_comb : (∫ t in Set.Ioc (0 : ℝ) a, t * Real.exp (-t * x)) +
          bernNeg a * (∫ t in Set.Ioc (0 : ℝ) a, Real.exp (-t * x)) -
          (∫ t in Set.Ioc (0 : ℝ) a, Real.exp (-t * x) * bernNeg (a - t)) =
          ∫ t in Set.Ioc (0 : ℝ) a, Real.exp (-t * x) * (bernPos a - bernPos (a - t)) := by
        rw [← integral_const_mul]
        have hadd : IntegrableOn (fun t : ℝ => t * Real.exp (-t * x) + bernNeg a * Real.exp (-t * x))
            (Set.Ioc 0 a) volume := hint_Ioc_t.add (hint_Ioc_1.const_mul _)
        rw [← integral_add hint_Ioc_t (hint_Ioc_1.const_mul _)]
        change (∫ t in Set.Ioc (0 : ℝ) a, (t * Real.exp (-t * x) + bernNeg a * Real.exp (-t * x))) -
            (∫ t in Set.Ioc (0 : ℝ) a, Real.exp (-t * x) * bernNeg (a - t)) = _
        rw [← integral_sub hadd hint_Ioc_b]
        refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
        rw [bernPos_eq_add_bernNeg a, bernPos_eq_add_bernNeg (a - t)]; ring
      have hIoi_comb : (∫ t in Set.Ioi (0 : ℝ), (a + t) * Real.exp (-(a + t) * x)) +
          bernNeg a * (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(a + t) * x)) -
          (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(a + t) * x) * bernPos t) =
          ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(a + t) * x) * (bernPos a - bernNeg t) := by
        rw [← integral_const_mul]
        have hadd : IntegrableOn (fun t : ℝ => (a + t) * Real.exp (-(a + t) * x) +
            bernNeg a * Real.exp (-(a + t) * x)) (Set.Ioi 0) volume :=
          hint_Ioi_at.add (hint_Ioi_1.const_mul _)
        rw [← integral_add hint_Ioi_at (hint_Ioi_1.const_mul _)]
        change (∫ t in Set.Ioi (0 : ℝ), ((a + t) * Real.exp (-(a + t) * x) +
            bernNeg a * Real.exp (-(a + t) * x))) -
            (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(a + t) * x) * bernPos t) = _
        rw [← integral_sub hadd hint_Ioi_bernPos]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        rw [bernPos_eq_add_bernNeg a, bernPos_eq_add_bernNeg t]; ring
      linarith
    rw [hbr]
    refine add_nonneg ?_ ?_
    · refine setIntegral_nonneg measurableSet_Ioc fun t ht => ?_
      have hle : bernPos (a - t) ≤ bernPos a :=
        (bernPos_strictMonoOn (Set.mem_Ici.mpr (sub_nonneg.mpr ht.2))
          (Set.mem_Ici.mpr ha.le) (by linarith [ht.1])).le
      exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hle)
    · refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
      have hle : bernNeg t ≤ bernPos a :=
        (bernNeg_lt_one (Set.mem_Ioi.mp ht)).le.trans (one_lt_bernPos ha).le
      exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hle)
  · rw [← sub_nonpos, gvm_eq_series ha hx, hexp_euler, ← mul_sub]
    refine mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ?_
    have hbr : bernNeg a / x +
        (∑' n : ℕ, Real.exp (-a * ((n + 1 : ℕ) : ℝ)) *
          (1 / (x - ((n + 1 : ℕ) : ℝ)) ^ 2 - a / (x - ((n + 1 : ℕ) : ℝ)))) -
        (Real.exp (-a * x) * (∑' j : ℕ, (1 : ℝ) / (x + (j : ℝ)) ^ 2) +
          ∑' n : ℕ, Real.exp (-a * x) / (x - ((n + 1 : ℕ) : ℝ)) ^ 2) =
        (∫ t in Set.Ioc (0 : ℝ) a, Real.exp (-t * x) * (bernNeg a - bernNeg (a - t))) +
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(a + t) * x) * (bernNeg a - bernPos t)) := by
      have hrearr : bernNeg a / x +
          (∑' n : ℕ, Real.exp (-a * ((n + 1 : ℕ) : ℝ)) *
            (1 / (x - ((n + 1 : ℕ) : ℝ)) ^ 2 - a / (x - ((n + 1 : ℕ) : ℝ)))) -
          (Real.exp (-a * x) * (∑' j : ℕ, (1 : ℝ) / (x + (j : ℝ)) ^ 2) +
            ∑' n : ℕ, Real.exp (-a * x) / (x - ((n + 1 : ℕ) : ℝ)) ^ 2) =
          bernNeg a * (1 / x) +
          ((∑' n : ℕ, Real.exp (-a * ((n + 1 : ℕ) : ℝ)) *
            (1 / (x - ((n + 1 : ℕ) : ℝ)) ^ 2 - a / (x - ((n + 1 : ℕ) : ℝ)))) -
            ∑' n : ℕ, Real.exp (-a * x) / (x - ((n + 1 : ℕ) : ℝ)) ^ 2) -
          Real.exp (-a * x) * (∑' j : ℕ, (1 : ℝ) / (x + (j : ℝ)) ^ 2) := by ring
      rw [hrearr, h1x_split, hSum2, hsum_sub]
      have hIoc_comb : bernNeg a * (∫ t in Set.Ioc (0 : ℝ) a, Real.exp (-t * x)) -
          (∫ t in Set.Ioc (0 : ℝ) a, Real.exp (-t * x) * bernNeg (a - t)) =
          ∫ t in Set.Ioc (0 : ℝ) a, Real.exp (-t * x) * (bernNeg a - bernNeg (a - t)) := by
        rw [← integral_const_mul, ← integral_sub (hint_Ioc_1.const_mul _) hint_Ioc_b]
        refine setIntegral_congr_fun measurableSet_Ioc fun t _ => by ring
      have hIoi_comb : bernNeg a * (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(a + t) * x)) -
          (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(a + t) * x) * bernPos t) =
          ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(a + t) * x) * (bernNeg a - bernPos t) := by
        rw [← integral_const_mul, ← integral_sub (hint_Ioi_1.const_mul _) hint_Ioi_bernPos]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
      linarith
    rw [hbr]
    refine add_nonpos ?_ ?_
    · refine setIntegral_nonpos measurableSet_Ioc fun t ht => ?_
      have hle : bernNeg a ≤ bernNeg (a - t) :=
        (bernNeg_strictAntiOn (Set.mem_Ici.mpr (sub_nonneg.mpr ht.2))
          (Set.mem_Ici.mpr ha.le) (by linarith [ht.1])).le
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hle)
    · refine setIntegral_nonpos measurableSet_Ioi fun t ht => ?_
      have hle : bernNeg a ≤ bernPos t :=
        (bernNeg_lt_one ha).le.trans (one_lt_bernPos (Set.mem_Ioi.mp ht)).le
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hle)

/-- **Graham–Vaaler Majorant Theorem**: for all `a > 0` and ALL `x : ℝ`,
    `e^{-a x} 1_{[0, ∞)}(x) ≤ gvM a x`. -/
theorem gvM_ge_exp {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (if 0 ≤ x then Real.exp (-a * x) else 0) ≤ gvM a x := by
  by_cases hInt : ∃ m : ℤ, x = (m : ℝ)
  · obtain ⟨m, rfl⟩ := hInt
    by_cases hm : 0 ≤ m
    · rw [if_pos (by exact_mod_cast hm)]
      let seq : ℕ → ℝ := fun k => (m : ℝ) + 1 / ((k + 2 : ℕ) : ℝ)
      have hseq_lim : Tendsto seq atTop (𝓝 (m : ℝ)) := by
        have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k => by
            simp only [Function.comp_apply, one_div]; push_cast; ring_nf
        simpa [seq] using (tendsto_const_nhds (x := (m : ℝ))).add h0
      have hle : ∀ k : ℕ, Real.exp (-a * seq k) ≤ gvM a (seq k) := fun k => by
        have hkpos : (0 : ℝ) < 1 / ((k + 2 : ℕ) : ℝ) := by positivity
        have hklt1 : 1 / ((k + 2 : ℕ) : ℝ) < 1 := by
          rw [div_lt_one (by positivity)]; norm_cast; omega
        have hpos : 0 < seq k := by
          have hmR : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          dsimp only [seq]; linarith
        have hnotint : ∀ n : ℤ, seq k ≠ (n : ℝ) := fun n hn => by
          dsimp only [seq] at hn
          have h1 : (m : ℝ) < (n : ℝ) := by linarith
          have h2 : (n : ℝ) < ((m + 1 : ℤ) : ℝ) := by push_cast; linarith
          have h1z : m < n := by exact_mod_cast h1
          have h2z : n < m + 1 := by exact_mod_cast h2
          omega
        exact (gvM_ge_exp_and_gvm_le_exp_of_pos ha hpos hnotint).1
      have hlimL : Tendsto (fun k => Real.exp (-a * seq k)) atTop (𝓝 (Real.exp (-a * (m : ℝ)))) :=
        ((by fun_prop : Continuous fun t : ℝ => Real.exp (-a * t)).tendsto _).comp hseq_lim
      have hlimR : Tendsto (fun k => gvM a (seq k)) atTop (𝓝 (gvM a (m : ℝ))) :=
        ((continuous_gvM ha).tendsto _).comp hseq_lim
      exact le_of_tendsto_of_tendsto hlimL hlimR (Eventually.of_forall hle)
    · have hm_lt : m < 0 := not_le.mp hm
      rw [if_neg (by exact_mod_cast not_le.mpr hm_lt)]
      let seq : ℕ → ℝ := fun k => (m : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)
      have hseq_lim : Tendsto seq atTop (𝓝 (m : ℝ)) := by
        have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k => by
            simp only [Function.comp_apply, one_div]; push_cast; ring_nf
        simpa [seq] using (tendsto_const_nhds (x := (m : ℝ))).sub h0
      have hle : ∀ k : ℕ, (0 : ℝ) ≤ gvM a (seq k) := fun k => by
        have hkpos : (0 : ℝ) < 1 / ((k + 2 : ℕ) : ℝ) := by positivity
        have hklt1 : 1 / ((k + 2 : ℕ) : ℝ) < 1 := by
          rw [div_lt_one (by positivity)]; norm_cast; omega
        have hneg : seq k < 0 := by
          have hmR : (m : ℝ) < 0 := by exact_mod_cast hm_lt
          dsimp only [seq]; linarith
        have hnotint : ∀ n : ℤ, seq k ≠ (n : ℝ) := fun n hn => by
          dsimp only [seq] at hn
          have h1 : ((m - 1 : ℤ) : ℝ) < (n : ℝ) := by push_cast; linarith
          have h2 : (n : ℝ) < (m : ℝ) := by linarith
          have h1z : m - 1 < n := by exact_mod_cast h1
          have h2z : n < m := by exact_mod_cast h2
          omega
        exact (gvM_nonneg_and_gvm_nonpos_of_neg ha hneg hnotint).1
      have hlimR : Tendsto (fun k => gvM a (seq k)) atTop (𝓝 (gvM a (m : ℝ))) :=
        ((continuous_gvM ha).tendsto _).comp hseq_lim
      exact ge_of_tendsto hlimR (Eventually.of_forall hle)
  · push Not at hInt
    have hx0 : x ≠ 0 := by simpa using hInt 0
    rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
    · rw [if_neg (not_le.mpr hx_neg)]
      exact (gvM_nonneg_and_gvm_nonpos_of_neg ha hx_neg hInt).1
    · rw [if_pos hx_pos.le]
      exact (gvM_ge_exp_and_gvm_le_exp_of_pos ha hx_pos hInt).1

/-- **Graham–Vaaler Minorant Theorem**: for all `a > 0` and ALL `x : ℝ`,
    `gvm a x ≤ e^{-a x} 1_{[0, ∞)}(x)`. -/
theorem gvm_le_exp {a : ℝ} (ha : 0 < a) (x : ℝ) :
    gvm a x ≤ (if 0 ≤ x then Real.exp (-a * x) else 0) := by
  by_cases hInt : ∃ m : ℤ, x = (m : ℝ)
  · obtain ⟨m, rfl⟩ := hInt
    by_cases hm : 0 < m
    · rw [if_pos (by exact_mod_cast hm.le)]
      let seq : ℕ → ℝ := fun k => (m : ℝ) + 1 / ((k + 2 : ℕ) : ℝ)
      have hseq_lim : Tendsto seq atTop (𝓝 (m : ℝ)) := by
        have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k => by
            simp only [Function.comp_apply, one_div]; push_cast; ring_nf
        simpa [seq] using (tendsto_const_nhds (x := (m : ℝ))).add h0
      have hle : ∀ k : ℕ, gvm a (seq k) ≤ Real.exp (-a * seq k) := fun k => by
        have hkpos : (0 : ℝ) < 1 / ((k + 2 : ℕ) : ℝ) := by positivity
        have hklt1 : 1 / ((k + 2 : ℕ) : ℝ) < 1 := by
          rw [div_lt_one (by positivity)]; norm_cast; omega
        have hpos : 0 < seq k := by
          have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
          dsimp only [seq]; linarith
        have hnotint : ∀ n : ℤ, seq k ≠ (n : ℝ) := fun n hn => by
          dsimp only [seq] at hn
          have h1 : (m : ℝ) < (n : ℝ) := by linarith
          have h2 : (n : ℝ) < ((m + 1 : ℤ) : ℝ) := by push_cast; linarith
          have h1z : m < n := by exact_mod_cast h1
          have h2z : n < m + 1 := by exact_mod_cast h2
          omega
        exact (gvM_ge_exp_and_gvm_le_exp_of_pos ha hpos hnotint).2
      have hlimL : Tendsto (fun k => gvm a (seq k)) atTop (𝓝 (gvm a (m : ℝ))) :=
        ((continuous_gvm ha).tendsto _).comp hseq_lim
      have hlimR : Tendsto (fun k => Real.exp (-a * seq k)) atTop (𝓝 (Real.exp (-a * (m : ℝ)))) :=
        ((by fun_prop : Continuous fun t : ℝ => Real.exp (-a * t)).tendsto _).comp hseq_lim
      exact le_of_tendsto_of_tendsto hlimL hlimR (Eventually.of_forall hle)
    · have hm_le : m ≤ 0 := not_lt.mp hm
      let seq : ℕ → ℝ := fun k => (m : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)
      have hseq_lim : Tendsto seq atTop (𝓝 (m : ℝ)) := by
        have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k => by
            simp only [Function.comp_apply, one_div]; push_cast; ring_nf
        simpa [seq] using (tendsto_const_nhds (x := (m : ℝ))).sub h0
      have hle : ∀ k : ℕ, gvm a (seq k) ≤ (0 : ℝ) := fun k => by
        have hkpos : (0 : ℝ) < 1 / ((k + 2 : ℕ) : ℝ) := by positivity
        have hklt1 : 1 / ((k + 2 : ℕ) : ℝ) < 1 := by
          rw [div_lt_one (by positivity)]; norm_cast; omega
        have hneg : seq k < 0 := by
          have hmR : (m : ℝ) ≤ 0 := by exact_mod_cast hm_le
          dsimp only [seq]; linarith
        have hnotint : ∀ n : ℤ, seq k ≠ (n : ℝ) := fun n hn => by
          dsimp only [seq] at hn
          have h1 : ((m - 1 : ℤ) : ℝ) < (n : ℝ) := by push_cast; linarith
          have h2 : (n : ℝ) < (m : ℝ) := by linarith
          have h1z : m - 1 < n := by exact_mod_cast h1
          have h2z : n < m := by exact_mod_cast h2
          omega
        exact (gvM_nonneg_and_gvm_nonpos_of_neg ha hneg hnotint).2
      have hlimL : Tendsto (fun k => gvm a (seq k)) atTop (𝓝 (gvm a (m : ℝ))) :=
        ((continuous_gvm ha).tendsto _).comp hseq_lim
      have h0 : gvm a (m : ℝ) ≤ 0 := le_of_tendsto hlimL (Eventually.of_forall hle)
      split_ifs
      · exact h0.trans (Real.exp_pos _).le
      · exact h0
  · push Not at hInt
    have hx0 : x ≠ 0 := by simpa using hInt 0
    rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
    · rw [if_neg (not_le.mpr hx_neg)]
      exact (gvM_nonneg_and_gvm_nonpos_of_neg ha hx_neg hInt).2
    · rw [if_pos hx_pos.le]
      exact (gvM_ge_exp_and_gvm_le_exp_of_pos ha hx_pos hInt).2

end
end Buthe.Opt.Stage3Bandlimited
