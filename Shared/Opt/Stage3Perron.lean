import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Opt.FullRHAnalytic

/-!
# Stage 3 Hann (`cos²`) Smoothed Perron Inversion Formula

Constructs the compactly supported $C^2$ Hann (`cos²`) smoothing kernel $K_\delta$, its cumulative
distribution function $W_\delta$, its entire bilateral Laplace transform $\widehat{K}_\delta(s)$,
and proves:

1. **Exact `Λ(n) ≥ 0` Sandwich (`psi_le_psiSmooth`, `psiSmooth_le_psi`)**:
   $$\psi_\delta(\log x - \delta) \;\le\; \psi(x) \;\le\; \psi_\delta(\log x + \delta)$$
   for all $x \ge 1$ and $\delta > 0$, using ONLY `ArithmeticFunction.vonMangoldt_nonneg`.
2. **Closed Form, Entireness & $O(|y|^{-3})$ Decay of $\widehat{K}_\delta(s)$**:
   $$\widehat{K}_\delta(s) = \frac{\pi^2\,(e^{\delta s} - e^{-\delta s})}{2\delta s\,(\pi^2 + \delta^2 s^2)}$$
   with `Differentiable ℂ (hannHat δ)` and `hannHat δ 0 = 1`.
3. **Exact Vertical-Line Perron Inversion (`perron_hannCDF`)**:
   $$\frac{1}{2\pi}\int_{-\infty}^{\infty} e^{(c + i y)u}\,\frac{\widehat{K}_\delta(c + i y)}{c + i y}\,dy
     \;=\; W_\delta(u)$$
   for ALL $u \in \mathbb{R}$, $c > 0$, $\delta > 0$ via Mathlib's `Continuous.fourierInv_fourier_eq`
   and parametric differentiation under the integral sign.
4. **Smoothed Prime-Power Vertical Integral (`psiSmooth_eq_vertical_integral`)**:
   $$\psi_\delta(t) \;=\; \frac{1}{2\pi}\int_{-\infty}^{\infty}
     \left(-\frac{\zeta'}{\zeta}(2 + iy)\right) e^{(2 + iy)t}\,\frac{\widehat{K}_\delta(2 + iy)}{2 + iy}\,dy$$
   for all $t \in \mathbb{R}$ and $\delta > 0$.

ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`.
-/

namespace Buthe.Opt.Stage3Perron

open Complex Real MeasureTheory Filter Set Topology ArithmeticFunction
open scoped Real FourierTransform

noncomputable section

/-! ### 1. Hann (`cos²`) Kernel $K_\delta$ and Smooth Step $W_\delta$ -/

/-- Clamp `u` to `[-δ, δ]`, making piecewise `C¹`/`C²` definitions globally continuous in 1 line. -/
def clamp (δ u : ℝ) : ℝ := max (-δ) (min δ u)

/-- Compactly supported Hann (`cos²`) probability density on `[-δ, δ]`. -/
def hannKernel (δ u : ℝ) : ℝ :=
  (1 + Real.cos (Real.pi * clamp δ u / δ)) / (2 * δ)

/-- Antiderivative (`C²` smooth step) of `hannKernel δ`, transitioning from `0` on `(-∞, -δ]`
    to `1` on `[δ, ∞)`. -/
def hannCDF (δ u : ℝ) : ℝ :=
  1 / 2 + clamp δ u / (2 * δ) + Real.sin (Real.pi * clamp δ u / δ) / (2 * Real.pi)

/-- Smoothed Chebyshev `ψ` sum `∑' n, Λ(n) W_δ(t - log n)` (finitely supported!). -/
def psiSmooth (δ t : ℝ) : ℝ :=
  ∑' n : ℕ, Λ n * hannCDF δ (t - Real.log n)

lemma clamp_eq_neg_of_le {δ u : ℝ} (hδ : 0 < δ) (hu : u ≤ -δ) : clamp δ u = -δ := by
  unfold clamp
  rw [min_eq_right (by linarith), max_eq_left hu]

lemma clamp_eq_pos_of_ge {δ u : ℝ} (hδ : 0 < δ) (hu : δ ≤ u) : clamp δ u = δ := by
  unfold clamp
  rw [min_eq_left hu, max_eq_right (by linarith)]

lemma clamp_eq_self {δ u : ℝ} (h1 : -δ ≤ u) (h2 : u ≤ δ) : clamp δ u = u := by
  unfold clamp
  rw [min_eq_right h2, max_eq_right h1]

lemma clamp_neg {δ u : ℝ} (hδ : 0 < δ) : clamp δ (-u) = -clamp δ u := by
  by_cases h1 : u ≤ -δ
  · rw [clamp_eq_pos_of_ge hδ (by linarith), clamp_eq_neg_of_le hδ h1, neg_neg]
  · push Not at h1
    by_cases h2 : δ ≤ u
    · rw [clamp_eq_neg_of_le hδ (by linarith), clamp_eq_pos_of_ge hδ h2]
    · push Not at h2
      rw [clamp_eq_self (by linarith) (by linarith), clamp_eq_self h1.le h2.le]

lemma hannKernel_nonneg {δ : ℝ} (hδ : 0 < δ) (u : ℝ) : 0 ≤ hannKernel δ u := by
  unfold hannKernel
  have hcos : -1 ≤ Real.cos (Real.pi * clamp δ u / δ) := Real.neg_one_le_cos _
  exact div_nonneg (by linarith) (by positivity)

lemma hannKernel_eq_zero_of_le_neg {δ u : ℝ} (hδ : 0 < δ) (hu : u ≤ -δ) :
    hannKernel δ u = 0 := by
  unfold hannKernel
  rw [clamp_eq_neg_of_le hδ hu]
  have h : Real.pi * (-δ) / δ = -Real.pi := by field_simp [hδ.ne']
  rw [h, Real.cos_neg, Real.cos_pi]
  ring

lemma hannKernel_eq_zero_of_ge {δ u : ℝ} (hδ : 0 < δ) (hu : δ ≤ u) :
    hannKernel δ u = 0 := by
  unfold hannKernel
  rw [clamp_eq_pos_of_ge hδ hu]
  have h : Real.pi * δ / δ = Real.pi := by field_simp [hδ.ne']
  rw [h, Real.cos_pi]
  ring

lemma hannKernel_eq_of_mem {δ u : ℝ} (h1 : -δ ≤ u) (h2 : u ≤ δ) :
    hannKernel δ u = (1 + Real.cos (Real.pi * u / δ)) / (2 * δ) := by
  unfold hannKernel
  rw [clamp_eq_self h1 h2]

lemma hannKernel_neg {δ : ℝ} (hδ : 0 < δ) (u : ℝ) : hannKernel δ (-u) = hannKernel δ u := by
  unfold hannKernel
  rw [clamp_neg hδ, mul_neg, neg_div, Real.cos_neg]

lemma continuous_hannKernel (δ : ℝ) : Continuous (hannKernel δ) := by
  unfold hannKernel clamp
  fun_prop

lemma hannKernel_le {δ : ℝ} (hδ : 0 < δ) (u : ℝ) : hannKernel δ u ≤ 1 / δ := by
  unfold hannKernel
  have hcos : Real.cos (Real.pi * clamp δ u / δ) ≤ 1 := Real.cos_le_one _
  calc (1 + Real.cos (Real.pi * clamp δ u / δ)) / (2 * δ)
      ≤ (1 + 1) / (2 * δ) := div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = 1 / δ := by field_simp [hδ.ne']; ring

lemma hannCDF_eq_zero_of_le_neg {δ u : ℝ} (hδ : 0 < δ) (hu : u ≤ -δ) :
    hannCDF δ u = 0 := by
  unfold hannCDF
  rw [clamp_eq_neg_of_le hδ hu]
  have h1 : Real.pi * (-δ) / δ = -Real.pi := by field_simp [hδ.ne']
  rw [h1, Real.sin_neg, Real.sin_pi]
  field_simp [hδ.ne', Real.pi_ne_zero]
  ring

lemma hannCDF_eq_one_of_ge {δ u : ℝ} (hδ : 0 < δ) (hu : δ ≤ u) :
    hannCDF δ u = 1 := by
  unfold hannCDF
  rw [clamp_eq_pos_of_ge hδ hu]
  have h1 : Real.pi * δ / δ = Real.pi := by field_simp [hδ.ne']
  rw [h1, Real.sin_pi]
  field_simp [hδ.ne', Real.pi_ne_zero]
  ring

lemma hannCDF_eq_of_mem {δ u : ℝ} (h1 : -δ ≤ u) (h2 : u ≤ δ) :
    hannCDF δ u = 1 / 2 + u / (2 * δ) + Real.sin (Real.pi * u / δ) / (2 * Real.pi) := by
  unfold hannCDF
  rw [clamp_eq_self h1 h2]

lemma continuous_hannCDF (δ : ℝ) : Continuous (hannCDF δ) := by
  unfold hannCDF clamp
  fun_prop

private lemma hasDerivAt_hannCDF_formula {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    HasDerivAt (fun x => 1 / 2 + x / (2 * δ) + Real.sin (Real.pi * x / δ) / (2 * Real.pi))
      ((1 + Real.cos (Real.pi * u / δ)) / (2 * δ)) u := by
  have h1 : HasDerivAt (fun x : ℝ => 1 / 2 + x / (2 * δ)) (1 / (2 * δ)) u := by
    simpa using ((hasDerivAt_id u).div_const (2 * δ)).const_add (1 / 2 : ℝ)
  have harg : HasDerivAt (fun x : ℝ => Real.pi * x / δ) (Real.pi / δ) u := by
    simpa [mul_div_assoc] using ((hasDerivAt_id u).const_mul Real.pi).div_const δ
  have h2 : HasDerivAt (fun x : ℝ => Real.sin (Real.pi * x / δ) / (2 * Real.pi))
      (Real.cos (Real.pi * u / δ) * (Real.pi / δ) / (2 * Real.pi)) u :=
    (harg.sin).div_const (2 * Real.pi)
  have hsum := h1.add h2
  convert hsum using 1
  field_simp [hδ.ne', Real.pi_ne_zero]

theorem hasDerivAt_hannCDF {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    HasDerivAt (hannCDF δ) (hannKernel δ u) u := by
  rcases lt_trichotomy u (-δ) with hlt | heq | hgt
  · rw [hannKernel_eq_zero_of_le_neg hδ hlt.le]
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hlt] with x hx
    exact hannCDF_eq_zero_of_le_neg hδ (le_of_lt hx)
  · subst heq
    rw [hannKernel_eq_zero_of_le_neg hδ le_rfl]
    have hL : HasDerivWithinAt (hannCDF δ) 0 (Set.Iic (-δ)) (-δ) := by
      refine (hasDerivWithinAt_const (-δ) (Set.Iic (-δ)) (0 : ℝ)).congr ?_
        (hannCDF_eq_zero_of_le_neg hδ le_rfl)
      intro x hx
      exact hannCDF_eq_zero_of_le_neg hδ hx
    have hR : HasDerivWithinAt (hannCDF δ) 0 (Set.Ici (-δ)) (-δ) := by
      have hf := (hasDerivAt_hannCDF_formula hδ (-δ)).hasDerivWithinAt (s := Set.Ici (-δ))
      have hval : (1 + Real.cos (Real.pi * (-δ) / δ)) / (2 * δ) = 0 := by
        have h : Real.pi * (-δ) / δ = -Real.pi := by field_simp [hδ.ne']
        rw [h, Real.cos_neg, Real.cos_pi]; ring
      rw [hval] at hf
      refine hf.congr_of_eventuallyEq ?_ (hannCDF_eq_of_mem le_rfl (by linarith))
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (show -δ < δ by linarith)),
        self_mem_nhdsWithin] with x hx1 hx2
      exact hannCDF_eq_of_mem hx2 (le_of_lt hx1)
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
    exact hL.union hR
  · rcases lt_trichotomy u δ with hlt2 | heq2 | hgt2
    · rw [hannKernel_eq_of_mem hgt.le hlt2.le]
      refine (hasDerivAt_hannCDF_formula hδ u).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt, hlt2⟩] with x hx
      exact hannCDF_eq_of_mem hx.1.le hx.2.le
    · subst u
      rw [hannKernel_eq_zero_of_ge hδ le_rfl]
      have hR : HasDerivWithinAt (hannCDF δ) 0 (Set.Ici δ) δ := by
        refine (hasDerivWithinAt_const δ (Set.Ici δ) (1 : ℝ)).congr ?_
          (hannCDF_eq_one_of_ge hδ le_rfl)
        intro x hx
        exact hannCDF_eq_one_of_ge hδ hx
      have hL : HasDerivWithinAt (hannCDF δ) 0 (Set.Iic δ) δ := by
        have hf := (hasDerivAt_hannCDF_formula hδ δ).hasDerivWithinAt (s := Set.Iic δ)
        have hval : (1 + Real.cos (Real.pi * δ / δ)) / (2 * δ) = 0 := by
          have h : Real.pi * δ / δ = Real.pi := by field_simp [hδ.ne']
          rw [h, Real.cos_pi]; ring
        rw [hval] at hf
        refine hf.congr_of_eventuallyEq ?_ (hannCDF_eq_of_mem (by linarith) le_rfl)
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (show -δ < δ by linarith)),
          self_mem_nhdsWithin] with x hx1 hx2
        exact hannCDF_eq_of_mem (le_of_lt hx1) hx2
      rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
      exact hL.union hR
    · rw [hannKernel_eq_zero_of_ge hδ hgt2.le]
      refine (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hgt2] with x hx
      exact hannCDF_eq_one_of_ge hδ (le_of_lt hx)

theorem monotone_hannCDF {δ : ℝ} (hδ : 0 < δ) : Monotone (hannCDF δ) :=
  monotone_of_deriv_nonneg (fun u => (hasDerivAt_hannCDF hδ u).differentiableAt) fun u => by
    rw [(hasDerivAt_hannCDF hδ u).deriv]
    exact hannKernel_nonneg hδ u

lemma hannCDF_nonneg {δ : ℝ} (hδ : 0 < δ) (u : ℝ) : 0 ≤ hannCDF δ u := by
  by_cases h : u ≤ -δ
  · rw [hannCDF_eq_zero_of_le_neg hδ h]
  · calc (0 : ℝ) = hannCDF δ (-δ) := (hannCDF_eq_zero_of_le_neg hδ le_rfl).symm
      _ ≤ hannCDF δ u := monotone_hannCDF hδ (le_of_not_ge h)

lemma hannCDF_le_one {δ : ℝ} (hδ : 0 < δ) (u : ℝ) : hannCDF δ u ≤ 1 := by
  by_cases h : δ ≤ u
  · rw [hannCDF_eq_one_of_ge hδ h]
  · calc hannCDF δ u ≤ hannCDF δ δ := monotone_hannCDF hδ (le_of_not_ge h)
      _ = 1 := hannCDF_eq_one_of_ge hδ le_rfl

lemma summable_psiSmooth_term {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    Summable (fun n : ℕ => Λ n * hannCDF δ (t - Real.log n)) := by
  refine summable_of_ne_finset_zero (s := Finset.Ioc 0 ⌊Real.exp (t + δ)⌋₊) fun n hn => ?_
  simp only [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hn
  rcases hn with h0 | hgt
  · have : n = 0 := Nat.le_zero.mp h0
    subst this; simp [ArithmeticFunction.map_zero]
  · have hn_gt : Real.exp (t + δ) < (n : ℝ) :=
      lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hgt)
    have hlog : t + δ < Real.log (n : ℝ) := by
      have h1 := Real.log_lt_log (Real.exp_pos _) hn_gt
      rwa [Real.log_exp] at h1
    rw [hannCDF_eq_zero_of_le_neg hδ (by linarith), mul_zero]

/-- Exact `Λ(n) ≥ 0` Hann sandwich: `ψ_δ(log x - δ) ≤ ψ(x) ≤ ψ_δ(log x + δ)`. -/
theorem psiSmooth_sandwich {δ x : ℝ} (hδ : 0 < δ) (hx : 1 ≤ x) :
    psiSmooth δ (Real.log x - δ) ≤ Chebyshev.psi x ∧
    Chebyshev.psi x ≤ psiSmooth δ (Real.log x + δ) := by
  have hxPos : 0 < x := by linarith
  have hLoEq : (fun n : ℕ => Λ n * hannCDF δ (-(Real.log ((n : ℝ) / x)) - δ)) =
      (fun n : ℕ => Λ n * hannCDF δ ((Real.log x - δ) - Real.log n)) := by
    ext n
    by_cases h0 : n = 0
    · subst h0; simp [ArithmeticFunction.map_zero]
    · have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      rw [Real.log_div hnPos.ne' hxPos.ne']; ring_nf
  have hHiEq : (fun n : ℕ => Λ n * hannCDF δ (-(Real.log ((n : ℝ) / x)) + δ)) =
      (fun n : ℕ => Λ n * hannCDF δ ((Real.log x + δ) - Real.log n)) := by
    ext n
    by_cases h0 : n = 0
    · subst h0; simp [ArithmeticFunction.map_zero]
    · have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      rw [Real.log_div hnPos.ne' hxPos.ne']; ring_nf
  have hSand := Buthe.Opt.FullRHAnalytic.psi_tsum_sandwich hx
    (fun u => hannCDF δ (-u - δ))
    (fun u => hannCDF δ (-u + δ))
    (fun u _ => hannCDF_le_one hδ _)
    (fun u hu => by rw [hannCDF_eq_zero_of_le_neg hδ (by linarith)])
    (fun u hu => by rw [hannCDF_eq_one_of_ge hδ (by linarith)])
    (fun u _ => hannCDF_nonneg hδ _)
    (by rw [hLoEq]; exact summable_psiSmooth_term hδ _)
    (by rw [hHiEq]; exact summable_psiSmooth_term hδ _)
  rw [hLoEq, hHiEq] at hSand
  exact hSand

/-! ### 2. Entire Bilateral Laplace Transform $\widehat{K}_\delta(s)$ -/

/-- Bilateral Laplace transform of the Hann (`cos²`) kernel `K_δ`. -/
def hannHat (δ : ℝ) (s : ℂ) : ℂ :=
  ∫ v in (-δ)..δ, ((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℂ) * Complex.exp (s * v)

lemma hannHat_eq_integral {δ : ℝ} (hδ : 0 < δ) (s : ℂ) :
    hannHat δ s = ∫ v : ℝ, (hannKernel δ v : ℂ) * Complex.exp (s * v) := by
  unfold hannHat
  rw [intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)]
  have hEq : ∫ v in Set.Ioc (-δ) δ, ((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℂ) * Complex.exp (s * v) =
      ∫ v in Set.Ioc (-δ) δ, (hannKernel δ v : ℂ) * Complex.exp (s * v) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
    rw [hannKernel_eq_of_mem hv.1.le hv.2]
    push_cast; rfl
  rw [hEq]
  refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) fun v hv => ?_
  simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hv
  rcases hv with h1 | h2
  · rw [hannKernel_eq_zero_of_le_neg hδ h1]; simp
  · rw [hannKernel_eq_zero_of_ge hδ h2.le]; simp

lemma integral_hannKernel {δ : ℝ} (hδ : 0 < δ) :
    ∫ v in (-δ)..δ, (1 + Real.cos (Real.pi * v / δ)) / (2 * δ) = 1 := by
  have hderiv : ∀ v ∈ Set.uIcc (-δ) δ,
      HasDerivAt (fun x => 1 / 2 + x / (2 * δ) + Real.sin (Real.pi * x / δ) / (2 * Real.pi))
        ((1 + Real.cos (Real.pi * v / δ)) / (2 * δ)) v :=
    fun v _ => hasDerivAt_hannCDF_formula hδ v
  have hint : IntervalIntegrable (fun v => (1 + Real.cos (Real.pi * v / δ)) / (2 * δ)) volume (-δ) δ :=
    (by fun_prop : Continuous fun v => (1 + Real.cos (Real.pi * v / δ)) / (2 * δ)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1 : Real.pi * δ / δ = Real.pi := by field_simp [hδ.ne']
  have h2 : Real.pi * (-δ) / δ = -Real.pi := by field_simp [hδ.ne']
  rw [h1, h2, Real.sin_neg, Real.sin_pi]
  field_simp [hδ.ne', Real.pi_ne_zero]
  ring

theorem hannHat_zero {δ : ℝ} (hδ : 0 < δ) : hannHat δ 0 = 1 := by
  unfold hannHat
  simp only [zero_mul, Complex.exp_zero, mul_one]
  have h : (fun v : ℝ => ((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℂ)) =
      fun v : ℝ => (((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℝ) : ℂ) := by
    ext v; push_cast; rfl
  rw [h, intervalIntegral.integral_ofReal, integral_hannKernel hδ, Complex.ofReal_one]

/-- Exact closed form for `hannHat δ s` away from removable singularities `s = 0, ±iπ/δ`. -/
theorem hannHat_closed {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs0 : s ≠ 0)
    (hden : (Real.pi : ℂ) ^ 2 + ((δ : ℂ) * s) ^ 2 ≠ 0) :
    hannHat δ s =
      (Real.pi : ℂ) ^ 2 * (Complex.exp ((δ : ℂ) * s) - Complex.exp (-((δ : ℂ) * s))) /
        (2 * (δ : ℂ) * s * ((Real.pi : ℂ) ^ 2 + ((δ : ℂ) * s) ^ 2)) := by
  set ω : ℝ := Real.pi / δ with hω_def
  have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  have hsq : s ^ 2 + (ω : ℂ) ^ 2 ≠ 0 := by
    intro h0
    apply hden
    have : ((δ : ℂ) * s) ^ 2 + (Real.pi : ℂ) ^ 2 = (δ : ℂ) ^ 2 * (s ^ 2 + (ω : ℂ) ^ 2) := by
      rw [hω_def]; push_cast; field_simp [hδc]
    rw [add_comm, this, h0, mul_zero]
  let A : ℝ → ℂ := fun v =>
    Complex.exp (s * (v : ℂ)) / (2 * (δ : ℂ)) *
      (1 / s + (s * (Real.cos (ω * v) : ℂ) + (ω : ℂ) * (Real.sin (ω * v) : ℂ)) /
        (s ^ 2 + (ω : ℂ) ^ 2))
  have hA : ∀ v ∈ Set.uIcc (-δ) δ,
      HasDerivAt A (((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℂ) * Complex.exp (s * v)) v := by
    intro v _
    have hExp : HasDerivAt (fun x : ℝ => Complex.exp (s * (x : ℂ)))
        (Complex.exp (s * (v : ℂ)) * s) v := by
      have hx : HasDerivAt (fun x : ℝ => s * (x : ℂ)) s v := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul s
      simpa [mul_comm] using hx.cexp
    have hArg : HasDerivAt (fun x : ℝ => ω * x) ω v := by
      simpa using (hasDerivAt_id v).const_mul ω
    have hCos : HasDerivAt (fun x : ℝ => (Real.cos (ω * x) : ℂ))
        ((-(Real.sin (ω * v)) * ω : ℝ) : ℂ) v := by
      simpa using (hArg.cos).ofReal_comp
    have hSin : HasDerivAt (fun x : ℝ => (Real.sin (ω * x) : ℂ))
        ((Real.cos (ω * v) * ω : ℝ) : ℂ) v := by
      simpa using (hArg.sin).ofReal_comp
    have hTrig : HasDerivAt
        (fun x : ℝ => s * (Real.cos (ω * x) : ℂ) + (ω : ℂ) * (Real.sin (ω * x) : ℂ))
        (s * ((-(Real.sin (ω * v)) * ω : ℝ) : ℂ) + (ω : ℂ) * ((Real.cos (ω * v) * ω : ℝ) : ℂ)) v :=
      (hCos.const_mul s).add (hSin.const_mul (ω : ℂ))
    have hSec : HasDerivAt
        (fun x : ℝ => 1 / s + (s * (Real.cos (ω * x) : ℂ) + (ω : ℂ) * (Real.sin (ω * x) : ℂ)) /
          (s ^ 2 + (ω : ℂ) ^ 2))
        ((s * ((-(Real.sin (ω * v)) * ω : ℝ) : ℂ) + (ω : ℂ) * ((Real.cos (ω * v) * ω : ℝ) : ℂ)) /
          (s ^ 2 + (ω : ℂ) ^ 2)) v :=
      (hTrig.div_const _).const_add (1 / s)
    have hProd := (hExp.div_const (2 * (δ : ℂ))).mul hSec
    convert hProd using 1
    have hωv : Real.pi * v / δ = ω * v := by rw [hω_def]; ring
    rw [hωv]
    push_cast
    field_simp [hδc, hs0, hsq]
    ring
  have hint : IntervalIntegrable
      (fun v : ℝ => ((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℂ) * Complex.exp (s * v))
      volume (-δ) δ :=
    (by fun_prop : Continuous fun v : ℝ =>
      ((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℂ) * Complex.exp (s * v)).intervalIntegrable _ _
  unfold hannHat
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hA hint]
  dsimp only [A]
  have hωpos : ω * δ = Real.pi := by rw [hω_def]; field_simp [hδ.ne']
  have hωneg : ω * (-δ) = -Real.pi := by rw [hω_def]; field_simp [hδ.ne']
  rw [hωpos, hωneg, Real.cos_neg, Real.cos_pi, Real.sin_neg, Real.sin_pi]
  push_cast
  rw [hω_def]; push_cast
  have hneg_exp : s * (-(δ : ℂ)) = -((δ : ℂ) * s) := by ring
  have hpos_exp : s * (δ : ℂ) = (δ : ℂ) * s := by ring
  have hsq_eq : s ^ 2 + ((Real.pi : ℂ) / (δ : ℂ)) ^ 2 =
      ((Real.pi : ℂ) ^ 2 + ((δ : ℂ) * s) ^ 2) / (δ : ℂ) ^ 2 := by
    field_simp [hδc]; ring
  rw [hneg_exp, hpos_exp, hsq_eq]
  have hden2 : (δ : ℂ) ^ 2 * s ^ 2 + (Real.pi : ℂ) ^ 2 ≠ 0 := by
    intro h0; apply hden; linear_combination h0
  field_simp [hδc, hs0, hden, hden2]
  have hinv := mul_inv_cancel₀ hden2
  linear_combination -(Complex.exp ((δ : ℂ) * s) - Complex.exp (-((δ : ℂ) * s))) * hinv

/-- `hannHat δ` is an entire holomorphic function on `ℂ`. -/
theorem differentiable_hannHat {δ : ℝ} (hδ : 0 < δ) : Differentiable ℂ (hannHat δ) := by
  intro s₀
  let F : ℂ → ℝ → ℂ := fun s v =>
    ((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℂ) * Complex.exp (s * v)
  let F' : ℂ → ℝ → ℂ := fun s v =>
    ((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℂ) * (Complex.exp (s * v) * (v : ℂ))
  have hderiv : HasDerivAt (hannHat δ) (∫ v in (-δ)..δ, F' s₀ v) s₀ := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := fun _ => (1 / δ) * (Real.exp (δ * (‖s₀‖ + 1)) * δ))
      (Metric.ball_mem_nhds s₀ zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Eventually.of_forall fun s =>
        (by fun_prop : Continuous (F s)).aestronglyMeasurable
    · exact (by fun_prop : Continuous (F s₀)).intervalIntegrable _ _
    · exact (by fun_prop : Continuous (F' s₀)).aestronglyMeasurable
    · refine Eventually.of_forall fun v hv s hs => ?_
      have hv' : |v| ≤ δ := by
        rw [Set.uIoc_of_le (by linarith : -δ ≤ δ)] at hv
        exact abs_le.mpr ⟨hv.1.le, hv.2⟩
      have hs' : ‖s‖ ≤ ‖s₀‖ + 1 := by
        have hdist : ‖s - s₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
        calc ‖s‖ = ‖(s - s₀) + s₀‖ := by ring_nf
          _ ≤ ‖s - s₀‖ + ‖s₀‖ := norm_add_le _ _
          _ ≤ 1 + ‖s₀‖ := by linarith
          _ = ‖s₀‖ + 1 := by ring
      have hK : ‖((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℂ)‖ ≤ 1 / δ := by
        have hre : ((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℂ) =
            (((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℝ) : ℂ) := by push_cast; rfl
        rw [hre, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
        · have := Real.cos_le_one (Real.pi * v / δ)
          calc (1 + Real.cos (Real.pi * v / δ)) / (2 * δ) ≤ (1 + 1) / (2 * δ) :=
                div_le_div_of_nonneg_right (by linarith) (by positivity)
            _ = 1 / δ := by field_simp [hδ.ne']; ring
        · exact div_nonneg (by linarith [Real.neg_one_le_cos (Real.pi * v / δ)]) (by positivity)
      have hexp : ‖Complex.exp (s * (v : ℂ))‖ ≤ Real.exp (δ * (‖s₀‖ + 1)) := by
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        have hre : (s * (v : ℂ)).re = s.re * v := by simp
        rw [hre]
        calc s.re * v ≤ |s.re * v| := le_abs_self _
          _ = |s.re| * |v| := abs_mul _ _
          _ ≤ ‖s‖ * δ := mul_le_mul (Complex.abs_re_le_norm s) hv' (abs_nonneg _) (norm_nonneg _)
          _ ≤ (‖s₀‖ + 1) * δ := mul_le_mul_of_nonneg_right hs' hδ.le
          _ = δ * (‖s₀‖ + 1) := mul_comm _ _
      show ‖F' s v‖ ≤ (1 / δ) * (Real.exp (δ * (‖s₀‖ + 1)) * δ)
      dsimp only [F']
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hK (mul_le_mul hexp hv' (abs_nonneg _) (Real.exp_nonneg _))
        (by positivity) (by positivity)
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun v _ s _ => ?_
      have h1 : HasDerivAt (fun z : ℂ => z * (v : ℂ)) (v : ℂ) s := by
        simpa using (hasDerivAt_id s).mul_const (v : ℂ)
      exact (h1.cexp).const_mul _
  exact hderiv.differentiableAt

/-- Uniform exponential bound `‖hannHat δ s‖ ≤ exp (δ |Re s|)`. -/
theorem norm_hannHat_le {δ : ℝ} (hδ : 0 < δ) (s : ℂ) :
    ‖hannHat δ s‖ ≤ Real.exp (δ * |s.re|) := by
  unfold hannHat
  have hle : -δ ≤ δ := by linarith
  calc ‖∫ v in (-δ)..δ, ((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℂ) * Complex.exp (s * v)‖
      ≤ ∫ v in (-δ)..δ, ‖((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℂ) * Complex.exp (s * v)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hle
    _ ≤ ∫ v in (-δ)..δ, ((1 + Real.cos (Real.pi * v / δ)) / (2 * δ)) * Real.exp (δ * |s.re|) := by
        refine intervalIntegral.integral_mono_on hle ?_ ?_ fun v hv => ?_
        · exact (by fun_prop : Continuous fun v : ℝ =>
            ‖((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℂ) * Complex.exp (s * v)‖).intervalIntegrable _ _
        · exact (by fun_prop : Continuous fun v : ℝ =>
            ((1 + Real.cos (Real.pi * v / δ)) / (2 * δ)) * Real.exp (δ * |s.re|)).intervalIntegrable _ _
        · rw [norm_mul, Complex.norm_exp]
          have hK0 : 0 ≤ (1 + Real.cos (Real.pi * v / δ)) / (2 * δ) :=
            div_nonneg (by linarith [Real.neg_one_le_cos (Real.pi * v / δ)]) (by positivity)
          have hKn : ‖((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℂ)‖ =
              (1 + Real.cos (Real.pi * v / δ)) / (2 * δ) := by
            have hre : ((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℂ) =
                (((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℝ) : ℂ) := by push_cast; rfl
            rw [hre, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hK0]
          rw [hKn]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK0
          have hre : (s * (v : ℂ)).re = s.re * v := by simp
          rw [hre]
          have hv' : |v| ≤ δ := abs_le.mpr hv
          calc s.re * v ≤ |s.re * v| := le_abs_self _
            _ = |s.re| * |v| := abs_mul _ _
            _ ≤ |s.re| * δ := mul_le_mul_of_nonneg_left hv' (abs_nonneg _)
            _ = δ * |s.re| := mul_comm _ _
    _ = (∫ v in (-δ)..δ, (1 + Real.cos (Real.pi * v / δ)) / (2 * δ)) * Real.exp (δ * |s.re|) :=
        intervalIntegral.integral_mul_const _ _
    _ = Real.exp (δ * |s.re|) := by rw [integral_hannKernel hδ, one_mul]

/-- Explicit $O(|y|^{-3})$ decay bound for `hannHat δ s` whenever `π² + δ² (Re s)² < δ² (Im s)²`. -/
theorem norm_hannHat_decay {δ : ℝ} (hδ : 0 < δ) {s : ℂ}
    (him : Real.pi ^ 2 + δ ^ 2 * s.re ^ 2 < δ ^ 2 * s.im ^ 2) :
    ‖hannHat δ s‖ ≤
      Real.pi ^ 2 * Real.exp (δ * |s.re|) /
        (δ * |s.im| * (δ ^ 2 * s.im ^ 2 - δ ^ 2 * s.re ^ 2 - Real.pi ^ 2)) := by
  have him_pos : 0 < |s.im| := by
    by_contra h0
    push Not at h0
    have hzero : s.im = 0 := abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))
    rw [hzero] at him
    nlinarith [Real.pi_pos]
  have hs0 : s ≠ 0 := fun h => by subst h; simp at him_pos
  have hgap : 0 < δ ^ 2 * s.im ^ 2 - δ ^ 2 * s.re ^ 2 - Real.pi ^ 2 := by linarith
  have hden_re : (((Real.pi : ℂ) ^ 2 + ((δ : ℂ) * s) ^ 2).re) =
      Real.pi ^ 2 + δ ^ 2 * s.re ^ 2 - δ ^ 2 * s.im ^ 2 := by
    simp [sq, Complex.mul_re]; ring
  have hden_norm : δ ^ 2 * s.im ^ 2 - δ ^ 2 * s.re ^ 2 - Real.pi ^ 2 ≤
      ‖(Real.pi : ℂ) ^ 2 + ((δ : ℂ) * s) ^ 2‖ := by
    calc δ ^ 2 * s.im ^ 2 - δ ^ 2 * s.re ^ 2 - Real.pi ^ 2
        = -(((Real.pi : ℂ) ^ 2 + ((δ : ℂ) * s) ^ 2).re) := by rw [hden_re]; ring
      _ ≤ |(((Real.pi : ℂ) ^ 2 + ((δ : ℂ) * s) ^ 2).re)| := neg_le_abs _
      _ ≤ ‖(Real.pi : ℂ) ^ 2 + ((δ : ℂ) * s) ^ 2‖ := Complex.abs_re_le_norm _
  have hden : (Real.pi : ℂ) ^ 2 + ((δ : ℂ) * s) ^ 2 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hden_norm; linarith
  rw [hannHat_closed hδ hs0 hden, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  have hnum : ‖Complex.exp ((δ : ℂ) * s) - Complex.exp (-((δ : ℂ) * s))‖ ≤
      2 * Real.exp (δ * |s.re|) := by
    calc ‖Complex.exp ((δ : ℂ) * s) - Complex.exp (-((δ : ℂ) * s))‖
        ≤ ‖Complex.exp ((δ : ℂ) * s)‖ + ‖Complex.exp (-((δ : ℂ) * s))‖ := norm_sub_le _ _
      _ = Real.exp (δ * s.re) + Real.exp (-(δ * s.re)) := by
          simp [Complex.norm_exp]
      _ ≤ Real.exp (δ * |s.re|) + Real.exp (δ * |s.re|) := by
          refine add_le_add (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_)
          · exact mul_le_mul_of_nonneg_left (le_abs_self _) hδ.le
          · calc -(δ * s.re) = δ * (-s.re) := by ring
              _ ≤ δ * |s.re| := mul_le_mul_of_nonneg_left (neg_le_abs _) hδ.le
      _ = 2 * Real.exp (δ * |s.re|) := by ring
  have hden_lo : 2 * δ * |s.im| * (δ ^ 2 * s.im ^ 2 - δ ^ 2 * s.re ^ 2 - Real.pi ^ 2) ≤
      ‖2 * (δ : ℂ) * s * ((Real.pi : ℂ) ^ 2 + ((δ : ℂ) * s) ^ 2)‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hδ]
    have h1 : 2 * δ * |s.im| ≤ 2 * δ * ‖s‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm s) (by positivity)
    exact mul_le_mul h1 hden_norm hgap.le (by positivity)
  have hRHS : Real.pi ^ 2 * Real.exp (δ * |s.re|) /
      (δ * |s.im| * (δ ^ 2 * s.im ^ 2 - δ ^ 2 * s.re ^ 2 - Real.pi ^ 2)) =
      Real.pi ^ 2 * (2 * Real.exp (δ * |s.re|)) /
      (2 * δ * |s.im| * (δ ^ 2 * s.im ^ 2 - δ ^ 2 * s.re ^ 2 - Real.pi ^ 2)) := by
    field_simp [hδ.ne', him_pos.ne', hgap.ne']
  rw [hRHS]
  exact div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left hnum (by positivity))
    (by positivity) hden_lo

/-- `‖hannHat δ (c + y * I)‖` is integrable over `y : ℝ` for any `c : ℝ` and `δ > 0`. -/
theorem integrable_norm_hannHat_vertical {δ : ℝ} (hδ : 0 < δ) (c : ℝ) :
    Integrable (fun y : ℝ => ‖hannHat δ ((c : ℂ) + (y : ℂ) * I)‖) := by
  set Y0 : ℝ := max 1 (Real.sqrt (2 * ((Real.pi / δ) ^ 2 + c ^ 2))) with hY0_def
  have hY0_pos : 1 ≤ Y0 := le_max_left _ _
  set C0 : ℝ := max (Real.exp (δ * |c|) * (1 + Y0 ^ 2))
    (2 * Real.pi ^ 2 * Real.exp (δ * |c|) / δ ^ 3 * 2) with hC0_def
  have hC0_nonneg : 0 ≤ C0 := le_trans (by positivity) (le_max_left _ _)
  refine ((integrable_inv_one_add_sq.const_mul C0).mono' ?_ ?_)
  · exact (((differentiable_hannHat hδ).continuous.comp
      (by fun_prop : Continuous fun y : ℝ => (c : ℂ) + (y : ℂ) * I)).norm).aestronglyMeasurable
  · refine Eventually.of_forall fun y => ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    by_cases hy : |y| ≤ Y0
    · have h1 : ‖hannHat δ ((c : ℂ) + (y : ℂ) * I)‖ ≤ Real.exp (δ * |c|) := by
        simpa using norm_hannHat_le hδ ((c : ℂ) + (y : ℂ) * I)
      have hy2 : 1 + y ^ 2 ≤ 1 + Y0 ^ 2 := by
        have : y ^ 2 ≤ Y0 ^ 2 := by rw [← sq_abs y]; exact sq_le_sq' (by linarith [abs_nonneg y]) hy
        linarith
      calc ‖hannHat δ ((c : ℂ) + (y : ℂ) * I)‖
          ≤ Real.exp (δ * |c|) := h1
        _ = Real.exp (δ * |c|) * (1 + y ^ 2) * (1 + y ^ 2)⁻¹ := by
            field_simp [(by positivity : (0 : ℝ) < 1 + y ^ 2).ne']
        _ ≤ Real.exp (δ * |c|) * (1 + Y0 ^ 2) * (1 + y ^ 2)⁻¹ := by
            gcongr
        _ ≤ C0 * (1 + y ^ 2)⁻¹ := by
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · push Not at hy
      have hy1 : 1 < |y| := lt_of_le_of_lt hY0_pos hy
      have hy_abs_pos : 0 < |y| := by linarith
      have hy2_pos : 0 < y ^ 2 := by nlinarith [sq_abs y]
      have hsq_ge : 2 * ((Real.pi / δ) ^ 2 + c ^ 2) ≤ y ^ 2 := by
        have hsqrt : Real.sqrt (2 * ((Real.pi / δ) ^ 2 + c ^ 2)) ≤ |y| :=
          (le_max_right _ _).trans hy.le
        have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * ((Real.pi / δ) ^ 2 + c ^ 2))]) hsqrt
        rw [Real.sq_sqrt (by positivity), sq_abs] at hsq
        exact hsq
      have hgap_half : (1 / 2 : ℝ) * δ ^ 2 * y ^ 2 ≤ δ ^ 2 * y ^ 2 - δ ^ 2 * c ^ 2 - Real.pi ^ 2 := by
        have hmul : 2 * (Real.pi ^ 2 + δ ^ 2 * c ^ 2) ≤ δ ^ 2 * y ^ 2 := by
          have := mul_le_mul_of_nonneg_left hsq_ge (sq_nonneg δ)
          have hlhs : δ ^ 2 * (2 * ((Real.pi / δ) ^ 2 + c ^ 2)) = 2 * (Real.pi ^ 2 + δ ^ 2 * c ^ 2) := by
            field_simp [hδ.ne']
          linarith
        linarith
      have him : Real.pi ^ 2 + δ ^ 2 * c ^ 2 < δ ^ 2 * y ^ 2 := by
        nlinarith [sq_pos_of_pos hδ]
      have hdec := norm_hannHat_decay hδ (s := (c : ℂ) + (y : ℂ) * I) (by simpa using him)
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
        zero_add] at hdec
      have hden_ge : δ * |y| * ((1 / 2 : ℝ) * δ ^ 2 * y ^ 2) ≤
          δ * |y| * (δ ^ 2 * y ^ 2 - δ ^ 2 * c ^ 2 - Real.pi ^ 2) :=
        mul_le_mul_of_nonneg_left hgap_half (by positivity)
      have h1y2 : 1 + y ^ 2 ≤ 2 * y ^ 2 := by
        have : 1 ≤ y ^ 2 := by nlinarith [sq_abs y]
        linarith
      calc ‖hannHat δ ((c : ℂ) + (y : ℂ) * I)‖
          ≤ Real.pi ^ 2 * Real.exp (δ * |c|) /
              (δ * |y| * (δ ^ 2 * y ^ 2 - δ ^ 2 * c ^ 2 - Real.pi ^ 2)) := hdec
        _ ≤ Real.pi ^ 2 * Real.exp (δ * |c|) / (δ * |y| * ((1 / 2 : ℝ) * δ ^ 2 * y ^ 2)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        _ = 2 * Real.pi ^ 2 * Real.exp (δ * |c|) / δ ^ 3 * (|y| * y ^ 2)⁻¹ := by
            field_simp [hδ.ne', hy_abs_pos.ne', hy2_pos.ne']
        _ ≤ 2 * Real.pi ^ 2 * Real.exp (δ * |c|) / δ ^ 3 * (y ^ 2)⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact inv_anti₀ hy2_pos (by nlinarith)
        _ ≤ 2 * Real.pi ^ 2 * Real.exp (δ * |c|) / δ ^ 3 * (2 * (1 + y ^ 2)⁻¹) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hy2_pos (by positivity)]
            linarith
        _ = (2 * Real.pi ^ 2 * Real.exp (δ * |c|) / δ ^ 3 * 2) * (1 + y ^ 2)⁻¹ := by ring
        _ ≤ C0 * (1 + y ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- `‖hannHat δ (c + y * I) / (c + y * I)‖` is integrable over `y : ℝ` for `c > 0`, `δ > 0`. -/
theorem integrable_norm_hannHat_div {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    Integrable (fun y : ℝ => ‖hannHat δ ((c : ℂ) + (y : ℂ) * I) / ((c : ℂ) + (y : ℂ) * I)‖) := by
  refine ((integrable_norm_hannHat_vertical hδ c).const_mul c⁻¹).mono' ?_ ?_
  · have hne : ∀ y : ℝ, (c : ℂ) + (y : ℂ) * I ≠ 0 := fun y h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hc1 : Continuous (fun y : ℝ => hannHat δ ((c : ℂ) + (y : ℂ) * I)) :=
      (differentiable_hannHat hδ).continuous.comp (by fun_prop)
    have hc2 : Continuous (fun y : ℝ => (c : ℂ) + (y : ℂ) * I) := by fun_prop
    exact ((hc1.div hc2 hne).norm).aestronglyMeasurable
  · refine Eventually.of_forall fun y => ?_
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_div, div_eq_inv_mul]
    have hle : c ≤ ‖(c : ℂ) + (y : ℂ) * I‖ := by
      have hre := Complex.abs_re_le_norm ((c : ℂ) + (y : ℂ) * I)
      simpa [abs_of_pos hc] using hre
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc hle) (norm_nonneg _)

/-! ### 3. Exact Vertical-Line Perron Inversion via Mathlib Fourier Inversion -/

/-- Vertical-line inverse Laplace transform of `hannHat δ` recovers `hannKernel δ u`. -/
theorem perron_hannKernel {δ c : ℝ} (hδ : 0 < δ) (u : ℝ) :
    (∫ y : ℝ, Complex.exp (((c : ℂ) + (y : ℂ) * I) * (u : ℂ)) *
        hannHat δ ((c : ℂ) + (y : ℂ) * I)) / (2 * (Real.pi : ℂ)) =
      (hannKernel δ u : ℂ) := by
  let g : ℝ → ℂ := fun v => (hannKernel δ v : ℂ) * Complex.exp (-(c : ℂ) * (v : ℂ))
  have hg_cont : Continuous g := by
    have := continuous_hannKernel δ
    fun_prop
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -δ) (b := δ)) ?_
    intro v hv
    simp only [Function.mem_support, ne_eq] at hv
    by_contra hnot
    simp only [Set.mem_Icc, not_and_or, not_le] at hnot
    apply hv
    rcases hnot with h1 | h2
    · simp [g, hannKernel_eq_zero_of_le_neg hδ h1.le]
    · simp [g, hannKernel_eq_zero_of_ge hδ h2.le]
  have hg_int : Integrable g := hg_cont.integrable_of_hasCompactSupport hg_supp
  -- Identify `𝓕 g ξ = hannHat δ (c + (2πξ) I)`
  have hFg : ∀ ξ : ℝ, (𝓕 g) ξ = hannHat δ ((c : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I) := by
    intro ξ
    rw [Real.fourier_eq', hannHat_eq_integral hδ]
    rw [← MeasureTheory.integral_neg_eq_self (f := fun v : ℝ =>
      (hannKernel δ v : ℂ) * Complex.exp (((c : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I) * (v : ℂ)))]
    congr 1; ext v
    rw [hannKernel_neg hδ v]
    dsimp only [g]
    rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast; ring
  have hFg_int : Integrable (𝓕 g) := by
    have hfun : 𝓕 g = fun ξ : ℝ => hannHat δ ((c : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I) :=
      funext hFg
    rw [hfun]
    have h1 : Integrable (fun y : ℝ => hannHat δ ((c : ℂ) + (y : ℂ) * I)) := by
      refine (integrable_norm_hannHat_vertical hδ c).mono' ?_ (Eventually.of_forall fun _ => le_rfl)
      exact ((differentiable_hannHat hδ).continuous.comp (by fun_prop)).aestronglyMeasurable
    exact h1.comp_mul_left' (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hinv := congrFun (hg_cont.fourierInv_fourier_eq hg_int hFg_int) u
  rw [Real.fourierInv_eq'] at hinv
  simp_rw [hFg, smul_eq_mul, RCLike.inner_apply, conj_trivial] at hinv
  -- Change variable `y = 2π ξ` in `∫ ξ, exp(2π i ξ u) * hannHat δ (c + 2π ξ I) = g u`
  have hsub := Measure.integral_comp_mul_left
    (g := fun y : ℝ => Complex.exp (I * (y : ℂ) * (u : ℂ)) * hannHat δ ((c : ℂ) + (y : ℂ) * I))
    (a := 2 * Real.pi)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  rw [abs_of_pos (inv_pos.mpr h2pi_pos)] at hsub
  have hlhs_eq : (∫ ξ : ℝ, Complex.exp ((↑(2 * Real.pi * (u * ξ)) * I)) *
      hannHat δ (↑c + ↑(2 * Real.pi * ξ) * I)) =
      ∫ ξ : ℝ, Complex.exp (I * ↑(2 * Real.pi * ξ) * ↑u) *
        hannHat δ (↑c + ↑(2 * Real.pi * ξ) * I) := by
    congr 1; ext ξ; congr 2; push_cast; ring
  rw [hlhs_eq, hsub] at hinv
  have hgu : (2 * Real.pi)⁻¹ •
      (∫ y : ℝ, Complex.exp (I * (y : ℂ) * (u : ℂ)) * hannHat δ ((c : ℂ) + (y : ℂ) * I)) =
      (hannKernel δ u : ℂ) * Complex.exp (-(c : ℂ) * (u : ℂ)) := hinv
  have hcu : Complex.exp ((c : ℂ) * (u : ℂ)) *
      ((∫ y : ℝ, Complex.exp (I * (y : ℂ) * (u : ℂ)) * hannHat δ ((c : ℂ) + (y : ℂ) * I)) /
        (2 * (Real.pi : ℂ))) = (hannKernel δ u : ℂ) := by
    have hsm : (2 * Real.pi)⁻¹ •
        (∫ y : ℝ, Complex.exp (I * (y : ℂ) * (u : ℂ)) * hannHat δ ((c : ℂ) + (y : ℂ) * I)) =
        (∫ y : ℝ, Complex.exp (I * (y : ℂ) * (u : ℂ)) * hannHat δ ((c : ℂ) + (y : ℂ) * I)) /
          (2 * (Real.pi : ℂ)) := by
      rw [Complex.real_smul, div_eq_inv_mul]; push_cast; rfl
    rw [← hsm, hgu]
    rw [mul_left_comm, ← Complex.exp_add]
    simp
  rw [← hcu, mul_div_assoc', ← MeasureTheory.integral_const_mul]
  congr 1; congr 1; ext y
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2; ring

/-- **Exact Hann (`cos²`) Perron Inversion Formula**:
    for all `δ > 0`, `c > 0`, and `u : ℝ`,
    `(1 / 2π) ∫_{-∞}^{∞} exp ((c + iy) u) · hannHat δ (c + iy) / (c + iy) dy = hannCDF δ u`. -/
theorem perron_hannCDF {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) (u : ℝ) :
    (∫ y : ℝ, Complex.exp (((c : ℂ) + (y : ℂ) * I) * (u : ℂ)) *
        hannHat δ ((c : ℂ) + (y : ℂ) * I) / ((c : ℂ) + (y : ℂ) * I)) / (2 * (Real.pi : ℂ)) =
      (hannCDF δ u : ℂ) := by
  let Φ : ℝ → ℂ := fun t =>
    (∫ y : ℝ, Complex.exp (((c : ℂ) + (y : ℂ) * I) * (t : ℂ)) *
      hannHat δ ((c : ℂ) + (y : ℂ) * I) / ((c : ℂ) + (y : ℂ) * I)) / (2 * (Real.pi : ℂ))
  have hne : ∀ y : ℝ, (c : ℂ) + (y : ℂ) * I ≠ 0 := fun y h => by
    have := congrArg Complex.re h; simp at this; linarith
  -- Step 1: `Φ'(t) = hannKernel δ t` for all `t : ℝ`
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ (hannKernel δ t : ℂ) t := by
    intro t
    let F : ℝ → ℝ → ℂ := fun x y =>
      Complex.exp (((c : ℂ) + (y : ℂ) * I) * (x : ℂ)) *
        hannHat δ ((c : ℂ) + (y : ℂ) * I) / ((c : ℂ) + (y : ℂ) * I)
    let F' : ℝ → ℝ → ℂ := fun x y =>
      Complex.exp (((c : ℂ) + (y : ℂ) * I) * (x : ℂ)) *
        hannHat δ ((c : ℂ) + (y : ℂ) * I)
    have hIntDeriv : HasDerivAt (fun x : ℝ => ∫ y : ℝ, F x y) (∫ y : ℝ, F' t y) t := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (α := ℝ) (𝕜 := ℝ) (E := ℂ)
        (F := F) (F' := F') (x₀ := t) (s := Metric.ball t 1)
        (bound := fun y => Real.exp (c * (t + 1)) * ‖hannHat δ ((c : ℂ) + (y : ℂ) * I)‖)
        (Metric.ball_mem_nhds t zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_).2
      · exact Eventually.of_forall fun x => by
          have hc0 : Continuous (fun y : ℝ => Complex.exp (((c : ℂ) + (y : ℂ) * I) * (x : ℂ))) := by fun_prop
          have hc1 : Continuous (fun y : ℝ => Complex.exp (((c : ℂ) + (y : ℂ) * I) * (x : ℂ)) *
              hannHat δ ((c : ℂ) + (y : ℂ) * I)) :=
            hc0.mul ((differentiable_hannHat hδ).continuous.comp (by fun_prop))
          exact (hc1.div (by fun_prop) hne).aestronglyMeasurable
      · refine ((integrable_norm_hannHat_div hδ hc).const_mul (Real.exp (c * t))).mono' ?_ ?_
        · have hc0 : Continuous (fun y : ℝ => Complex.exp (((c : ℂ) + (y : ℂ) * I) * (t : ℂ))) := by fun_prop
          have hc1 : Continuous (fun y : ℝ => Complex.exp (((c : ℂ) + (y : ℂ) * I) * (t : ℂ)) *
              hannHat δ ((c : ℂ) + (y : ℂ) * I)) :=
            hc0.mul ((differentiable_hannHat hδ).continuous.comp (by fun_prop))
          exact (hc1.div (by fun_prop) hne).aestronglyMeasurable
        · refine Eventually.of_forall fun y => ?_
          dsimp only [F]
          rw [mul_div_assoc, norm_mul, Complex.norm_exp]
          have hre : (((c : ℂ) + (y : ℂ) * I) * (t : ℂ)).re = c * t := by simp
          rw [hre]
      · exact (((by fun_prop : Continuous fun y : ℝ =>
            Complex.exp (((c : ℂ) + (y : ℂ) * I) * (t : ℂ))).mul
          ((differentiable_hannHat hδ).continuous.comp (by fun_prop)))).aestronglyMeasurable
      · refine Eventually.of_forall fun y x hx => ?_
        have hx' : x ≤ t + 1 := by
          have : |x - t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
          linarith [(abs_lt.mp this).2]
        dsimp only [F']
        rw [norm_mul, Complex.norm_exp]
        have hre : (((c : ℂ) + (y : ℂ) * I) * (x : ℂ)).re = c * x := by simp
        rw [hre]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx' hc.le)) (norm_nonneg _)
      · exact (integrable_norm_hannHat_vertical hδ c).const_mul (Real.exp (c * (t + 1)))
      · refine Eventually.of_forall fun y x _ => ?_
        have h1 : HasDerivAt (fun r : ℝ => ((c : ℂ) + (y : ℂ) * I) * (r : ℂ))
            ((c : ℂ) + (y : ℂ) * I) x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul ((c : ℂ) + (y : ℂ) * I)
        have h2 := ((h1.cexp).mul_const (hannHat δ ((c : ℂ) + (y : ℂ) * I))).div_const
          ((c : ℂ) + (y : ℂ) * I)
        convert h2 using 1
        dsimp only [F']
        field_simp [hne y]
    have hdiv := hIntDeriv.div_const (2 * (Real.pi : ℂ))
    rwa [perron_hannKernel hδ t] at hdiv
  -- Step 2: `Φ(t) - hannCDF δ t` has derivative `0` everywhere, hence is constant
  let D : ℝ → ℂ := fun t => Φ t - (hannCDF δ t : ℂ)
  have hD_deriv : ∀ t : ℝ, HasDerivAt D 0 t := fun t => by
    have h := (hΦ_deriv t).sub ((hasDerivAt_hannCDF hδ t).ofReal_comp)
    rw [sub_self] at h
    exact h
  have hD_const : ∀ t : ℝ, D t = D u := fun t =>
    is_const_of_deriv_eq_zero (fun x => (hD_deriv x).differentiableAt)
      (fun x => (hD_deriv x).deriv) t u
  -- Step 3: `D(t) → 0` as `t → -∞`
  have hΦ_zero : Tendsto Φ atBot (𝓝 0) := by
    set M : ℝ := (∫ y : ℝ, ‖hannHat δ ((c : ℂ) + (y : ℂ) * I) / ((c : ℂ) + (y : ℂ) * I)‖) /
      (2 * Real.pi)
    have hbound : ∀ t : ℝ, ‖Φ t‖ ≤ Real.exp (c * t) * M := by
      intro t
      dsimp only [Φ, M]
      rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc ‖∫ y : ℝ, Complex.exp (((c : ℂ) + (y : ℂ) * I) * (t : ℂ)) *
              hannHat δ ((c : ℂ) + (y : ℂ) * I) / ((c : ℂ) + (y : ℂ) * I)‖
          ≤ ∫ y : ℝ, ‖Complex.exp (((c : ℂ) + (y : ℂ) * I) * (t : ℂ)) *
              hannHat δ ((c : ℂ) + (y : ℂ) * I) / ((c : ℂ) + (y : ℂ) * I)‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ = ∫ y : ℝ, Real.exp (c * t) *
              ‖hannHat δ ((c : ℂ) + (y : ℂ) * I) / ((c : ℂ) + (y : ℂ) * I)‖ := by
            congr 1; ext y
            rw [mul_div_assoc, norm_mul, Complex.norm_exp]
            have hre : (((c : ℂ) + (y : ℂ) * I) * (t : ℂ)).re = c * t := by simp
            rw [hre]
        _ = Real.exp (c * t) *
              ∫ y : ℝ, ‖hannHat δ ((c : ℂ) + (y : ℂ) * I) / ((c : ℂ) + (y : ℂ) * I)‖ :=
            MeasureTheory.integral_const_mul _ _
    have hmul : Tendsto (fun t : ℝ => c * t) atBot atBot :=
      Tendsto.const_mul_atBot hc tendsto_id
    have hexp0 : Tendsto (fun t : ℝ => Real.exp (c * t) * M) atBot (𝓝 (0 * M)) :=
      (Real.tendsto_exp_atBot.comp hmul).mul_const M
    rw [zero_mul] at hexp0
    exact squeeze_zero_norm hbound hexp0
  have hCDF_zero : Tendsto (fun t : ℝ => (hannCDF δ t : ℂ)) atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.Iic_mem_atBot (-δ)] with t ht
    simp [hannCDF_eq_zero_of_le_neg hδ ht]
  have hD_zero : Tendsto D atBot (𝓝 0) := by
    simpa [D] using hΦ_zero.sub hCDF_zero
  have hD_eq : D u = 0 := by
    have hconst : Tendsto D atBot (𝓝 (D u)) :=
      tendsto_const_nhds.congr (fun x => (hD_const x).symm)
    exact tendsto_nhds_unique hconst hD_zero
  exact sub_eq_zero.mp hD_eq

/-! ### 4. Smoothed Prime-Power Sum as a Vertical Integral of `-ζ'/ζ` -/

/-- **Stage 3 Vertical-Line Identity**:
    for all `δ > 0` and `t : ℝ`,
    `ψ_δ(t) = (1 / 2π) ∫_{-∞}^{∞} (-ζ'/ζ(2 + iy)) · exp ((2 + iy) t) · hannHat δ (2 + iy) / (2 + iy) dy`. -/
theorem psiSmooth_eq_vertical_integral {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    (psiSmooth δ t : ℂ) =
      (∫ y : ℝ, (-logDeriv riemannZeta (2 + (y : ℂ) * I)) *
        Complex.exp ((2 + (y : ℂ) * I) * (t : ℂ)) *
        hannHat δ (2 + (y : ℂ) * I) / (2 + (y : ℂ) * I)) / (2 * (Real.pi : ℂ)) := by
  have hne : ∀ y : ℝ, (2 : ℂ) + (y : ℂ) * I ≠ 0 := fun y h => by
    have := congrArg Complex.re h; simp at this
  have hre2 : ∀ y : ℝ, 1 < ((2 : ℂ) + (y : ℂ) * I).re := fun y => by simp
  -- L-series of `Λ` on `Re(s) = 2`
  have hLsum : ∀ y : ℝ, HasSum (fun n : ℕ => LSeries.term (fun k : ℕ => (Λ k : ℂ)) (2 + (y : ℂ) * I) n)
      (-logDeriv riemannZeta (2 + (y : ℂ) * I)) := by
    intro y
    have h1 := LSeries_vonMangoldt_eq_deriv_riemannZeta_div (hre2 y)
    have h2 : LSeriesSummable (fun k : ℕ => (Λ k : ℂ)) (2 + (y : ℂ) * I) :=
      ArithmeticFunction.LSeriesSummable_vonMangoldt (hre2 y)
    have h3 : -deriv riemannZeta (2 + (y : ℂ) * I) / riemannZeta (2 + (y : ℂ) * I) =
        -logDeriv riemannZeta (2 + (y : ℂ) * I) := by
      rw [logDeriv_apply, neg_div]
    rw [← h3, ← h1]
    exact h2.hasSum
  have hNormTerm : ∀ (n : ℕ) (y : ℝ),
      ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) (2 + (y : ℂ) * I) n‖ =
        ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) 2 n‖ := by
    intro n y
    by_cases h0 : n = 0
    · subst h0; simp [LSeries.term]
    · simp only [LSeries.term, h0, ↓reduceIte, norm_div]
      congr 1
      rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h0),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h0)]
      simp
  have hSummable2 : Summable (fun n : ℕ => ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) 2 n‖) :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num : (1 : ℝ) < (2 : ℂ).re)).norm
  let K : ℝ → ℂ := fun y =>
    Complex.exp ((2 + (y : ℂ) * I) * (t : ℂ)) *
      hannHat δ (2 + (y : ℂ) * I) / (2 + (y : ℂ) * I)
  have hK_cont : Continuous K := by
    have hc0 : Continuous (fun y : ℝ => Complex.exp ((2 + (y : ℂ) * I) * (t : ℂ))) := by fun_prop
    have hc1 : Continuous (fun y : ℝ => Complex.exp ((2 + (y : ℂ) * I) * (t : ℂ)) *
        hannHat δ (2 + (y : ℂ) * I)) :=
      hc0.mul ((differentiable_hannHat hδ).continuous.comp (by fun_prop))
    exact hc1.div (by fun_prop) hne
  have hK_int : Integrable (fun y : ℝ => ‖K y‖) := by
    have hEq : (fun y : ℝ => ‖K y‖) = fun y : ℝ =>
        Real.exp (2 * t) * ‖hannHat δ ((2 : ℂ) + (y : ℂ) * I) / ((2 : ℂ) + (y : ℂ) * I)‖ := by
      ext y
      dsimp only [K]
      rw [mul_div_assoc, norm_mul, Complex.norm_exp]
      have hre : (((2 : ℂ) + (y : ℂ) * I) * (t : ℂ)).re = 2 * t := by simp
      rw [hre]
    rw [hEq]
    exact (integrable_norm_hannHat_div hδ (by norm_num : (0 : ℝ) < 2)).const_mul _
  -- Dominated convergence for `∑' n` and `∫ y`
  have hSwap : HasSum
      (fun n : ℕ => ∫ y : ℝ, LSeries.term (fun k : ℕ => (Λ k : ℂ)) (2 + (y : ℂ) * I) n * K y)
      (∫ y : ℝ, (-logDeriv riemannZeta (2 + (y : ℂ) * I)) * K y) := by
    refine hasSum_integral_of_dominated_convergence
      (fun n y => ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) 2 n‖ * ‖K y‖) ?_ ?_ ?_ ?_ ?_
    · intro n
      by_cases h0 : n = 0
      · subst h0; simp only [LSeries.term, ↓reduceIte, zero_mul]; exact aestronglyMeasurable_const
      · have hterm_cont : Continuous (fun y : ℝ => LSeries.term (fun k : ℕ => (Λ k : ℂ)) (2 + (y : ℂ) * I) n) := by
          simp only [LSeries.term, h0, ↓reduceIte]
          have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h0
          have hcpow : Continuous (fun y : ℝ => (n : ℂ) ^ ((2 : ℂ) + (y : ℂ) * I)) :=
            Continuous.const_cpow (by fun_prop) (Or.inl hnc)
          exact continuous_const.div hcpow fun y => Complex.cpow_ne_zero_iff.mpr (Or.inl hnc)
        exact (hterm_cont.mul hK_cont).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun y => ?_
      rw [norm_mul, hNormTerm n y]
    · exact Eventually.of_forall fun y => hSummable2.mul_right (‖K y‖)
    · simp_rw [tsum_mul_right]
      exact hK_int.const_mul _
    · exact Eventually.of_forall fun y => (hLsum y).mul_right (K y)
  -- Evaluate each term `n` via `perron_hannCDF`
  have hTermEval : ∀ n : ℕ,
      (∫ y : ℝ, LSeries.term (fun k : ℕ => (Λ k : ℂ)) (2 + (y : ℂ) * I) n * K y) / (2 * (Real.pi : ℂ)) =
        ((Λ n * hannCDF δ (t - Real.log n) : ℝ) : ℂ) := by
    intro n
    by_cases h0 : n = 0
    · subst h0; simp [LSeries.term, ArithmeticFunction.map_zero]
    · have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      have hIntEq : (fun y : ℝ => LSeries.term (fun k : ℕ => (Λ k : ℂ)) (2 + (y : ℂ) * I) n * K y) =
          fun y : ℝ => (Λ n : ℂ) *
            (Complex.exp (((2 : ℂ) + (y : ℂ) * I) * ((t - Real.log n : ℝ) : ℂ)) *
              hannHat δ ((2 : ℂ) + (y : ℂ) * I) / ((2 : ℂ) + (y : ℂ) * I)) := by
        ext y
        simp only [LSeries.term, h0, ↓reduceIte, K]
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr h0)]
        have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_log hnPos.le]
        rw [hlog, div_eq_mul_inv, ← Complex.exp_neg]
        have hmul : (Λ n : ℂ) * Complex.exp (-((Real.log (n : ℝ) : ℂ) * (2 + (y : ℂ) * I))) *
            (Complex.exp ((2 + (y : ℂ) * I) * (t : ℂ)) * hannHat δ (2 + (y : ℂ) * I) /
              (2 + (y : ℂ) * I)) =
            (Λ n : ℂ) * ((Complex.exp (-((Real.log (n : ℝ) : ℂ) * (2 + (y : ℂ) * I))) *
              Complex.exp ((2 + (y : ℂ) * I) * (t : ℂ))) *
              hannHat δ (2 + (y : ℂ) * I) / (2 + (y : ℂ) * I)) := by ring
        rw [hmul, ← Complex.exp_add]
        congr 4
        push_cast; ring
      have hP2 := perron_hannCDF hδ (by norm_num : (0 : ℝ) < 2) (t - Real.log n)
      simp only [Complex.ofReal_ofNat] at hP2
      rw [hIntEq, MeasureTheory.integral_const_mul, mul_div_assoc, hP2]
      push_cast; rfl
  have hDiv := hSwap.div_const (2 * (Real.pi : ℂ))
  have hSumEq : HasSum (fun n : ℕ => ((Λ n * hannCDF δ (t - Real.log n) : ℝ) : ℂ))
      ((∫ y : ℝ, (-logDeriv riemannZeta (2 + (y : ℂ) * I)) * K y) / (2 * (Real.pi : ℂ))) :=
    hDiv.congr_fun (fun n => (hTermEval n).symm)
  have hPsi : HasSum (fun n : ℕ => ((Λ n * hannCDF δ (t - Real.log n) : ℝ) : ℂ))
      (psiSmooth δ t : ℂ) := by
    exact (Complex.hasSum_ofReal.mpr (summable_psiSmooth_term hδ t).hasSum)
  have hres := hPsi.unique hSumEq
  simpa only [K, mul_div_assoc, mul_assoc] using hres

end
end Buthe.Opt.Stage3Perron
