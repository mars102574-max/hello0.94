import Opt.Stage3BandlimitedCert

/-!
# `1/γ`-Weighted Graham–Vaaler Midpoint Discretization Error (`Opt/Stage3BandlimitedWeighted.lean`)

Upgrades the uniform midpoint Lipschitz bound (`10 * Tmax + 70`) in `Opt/Stage3BandlimitedMain.lean`
to the sharp height-weighted Lipschitz bound:

For every zero box `b` with `b.lower ≥ 1`:
  `gvBoxLipWeight H Tmax b = Tmax * (2 / b.lower + 2 / H) + (4 / b.lower ^ 2 + 200 / H ^ 2)`.

This relaxes the midpoint discretization error across all `~73–107B` zeros up to `H ∈ [2.0e10, 3.15e10]`
by **`~10¹⁰×`** compared to unweighted `gvMidErrConst`:
- With box half-width `r = 2⁻²⁰` (`9.5 × 10⁻⁷`) at `x = 10¹⁹, H = 2.2 × 10¹⁰`,
  `gvMidErrConstWeighted ≤ 0.0072` (less than 1% of the `0.48` oscillatory budget!),
- Allowing high-height zeros (`γ ≳ 10⁶`) to skip multi-round in-kernel bisection completely,
  while low/mid-height zeros can be verified in 1 shot from known zeta zero tables (`[γ̃_k - ε, γ̃_k + ε]`).

ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`.
-/

namespace Buthe.Opt.Stage3BandlimitedWeighted

open Complex Real MeasureTheory Filter Set Topology ArithmeticFunction Buthe
open Buthe.Opt.Stage3Perron Buthe.Opt.Stage3ContourBounds Buthe.Opt.Stage3ExplicitFormula
open Buthe.Opt.Stage3Bandlimited Buthe.Opt.Stage3BandlimitedFormula
open Buthe.Opt.Stage3BandlimitedMain Buthe.Opt.Stage3BandlimitedCert
open Buthe.Opt.OAIRHBridge OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Real

noncomputable section

/-! ### 1. Definitions: Per-Box `1/γ`-Weighted Lipschitz Factor & Total Midpoint Error -/

/-- Sharp `1/γ`-weighted Lipschitz constant for a zero box `b` at cutoff `H` and `Tmax = log hi`.
    Every real zeta zero has `γ₁ ≈ 14.1347 ≥ 1`, so all nontrivial boxes take the `1/γ` branch;
    the `b.lower < 1` fallback keeps the theorem completely hypothesis-free on box lower bounds. -/
def gvBoxLipWeight (H Tmax : ℝ) (b : Buthe.ZeroBox) : ℝ :=
  if (1 : ℝ) ≤ (b.lower : ℝ) then
    Tmax * (2 / (b.lower : ℝ) + 2 / H) + (4 / (b.lower : ℝ) ^ 2 + 200 / H ^ 2)
  else
    10 * Tmax + 70

/-- Total `1/γ`-weighted midpoint discretization error for `gvBoxSumM` and `gvBoxSumm`. -/
def gvMidErrConstWeighted (H : ℝ) (boxes : List Buthe.ZeroBox) (Tmax : ℝ) : ℝ :=
  2 * (boxes.map fun b =>
    (b.multiplicity : ℝ) * boxHalfWidth b * gvBoxLipWeight H Tmax b).sum

/-! ### 2. Elementary Trigonometric Lower Bound for `‖1 - e^{-a ± iθ}‖` -/

private lemma sin_ge_two_div_pi_mul {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi / 2) :
    (2 / Real.pi) * x ≤ Real.sin x := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp
  rcases eq_or_lt_of_le hxpi with rfl | hx_lt
  · rw [Real.sin_pi_div_two]; field_simp [hpi.ne']; exact le_rfl
  by_contra hlt
  push Not at hlt
  have hsin_d : ∀ t : ℝ, HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hx_pos
    Real.continuous_sin.continuousOn (fun t _ => hsin_d t)
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hx_lt
    Real.continuous_sin.continuousOn (fun t _ => hsin_d t)
  have hcos1 : Real.cos c₁ < 2 / Real.pi := by
    rw [hslope₁, Real.sin_zero, sub_zero, sub_zero, div_lt_iff₀ hx_pos]
    linarith
  have hcos2 : 2 / Real.pi < Real.cos c₂ := by
    rw [hslope₂, Real.sin_pi_div_two, lt_div_iff₀ (by linarith : 0 < Real.pi / 2 - x)]
    have hmul : (2 / Real.pi) * (Real.pi / 2 - x) = 1 - (2 / Real.pi) * x := by
      field_simp [hpi.ne']
    linarith
  have hanti : Real.cos c₂ < Real.cos c₁ :=
    Real.strictAntiOn_cos
      ⟨hc₁.1.le, by linarith [hc₁.2]⟩
      ⟨by linarith [hc₂.1], by linarith [hc₂.2]⟩
      (lt_trans hc₁.2 hc₂.1)
  linarith

private lemma norm_one_sub_exp_neg_sub_ge {a θ : ℝ}
    (_ha0 : 0 ≤ a) (ha : a ≤ 1 / 50) (hθ0 : 0 ≤ θ) (hθ : θ ≤ Real.pi) :
    (3 / 5) * θ ≤ ‖1 - Complex.exp (-((a : ℂ)) - (θ : ℂ) * I)‖ := by
  set z : ℂ := 1 - Complex.exp (-((a : ℂ)) - (θ : ℂ) * I)
  have harg : -((a : ℂ)) - (θ : ℂ) * I = ((-a : ℝ) : ℂ) + ((-θ : ℝ) : ℂ) * I := by
    push_cast; ring
  have hexp_split : Complex.exp (-((a : ℂ)) - (θ : ℂ) * I) =
      ((Real.exp (-a) : ℝ) : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * I) := by
    rw [harg, Complex.exp_add, Complex.ofReal_exp]
  have hre : z.re = 1 - Real.exp (-a) * Real.cos θ := by
    dsimp only [z]; rw [Complex.sub_re, Complex.one_re, hexp_split, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Real.cos_neg]
    ring
  have him : z.im = Real.exp (-a) * Real.sin θ := by
    dsimp only [z]; rw [Complex.sub_im, Complex.one_im, hexp_split, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    ring
  have hsq_eq : ‖z‖ ^ 2 = (1 - Real.exp (-a)) ^ 2 + 4 * Real.exp (-a) * (Real.sin (θ / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hhalf : 1 - Real.cos θ = 2 * (Real.sin (θ / 2)) ^ 2 := by
      have hc := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at hc
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    linear_combination (Real.exp (-a)) ^ 2 * hcs + 2 * Real.exp (-a) * hhalf
  have hexp_ge : (49 / 50 : ℝ) ≤ Real.exp (-a) := by
    have := Real.add_one_le_exp (-a)
    linarith
  have hsin_ge : θ / Real.pi ≤ Real.sin (θ / 2) := by
    have h := sin_ge_two_div_pi_mul (by linarith : 0 ≤ θ / 2) (by linarith : θ / 2 ≤ Real.pi / 2)
    have heq : (2 / Real.pi) * (θ / 2) = θ / Real.pi := by ring
    linarith
  have hsin_sq : (θ / Real.pi) ^ 2 ≤ (Real.sin (θ / 2)) ^ 2 := by
    have hnn : 0 ≤ θ / Real.pi := div_nonneg hθ0 Real.pi_pos.le
    nlinarith
  have hpi2 : Real.pi ^ 2 ≤ 10 := by
    have hp1 : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
    nlinarith [Real.pi_pos]
  have hsq_ge : ((3 / 5) * θ) ^ 2 ≤ ‖z‖ ^ 2 := by
    have h1 : 4 * (49 / 50 : ℝ) * (θ / Real.pi) ^ 2 ≤ 4 * Real.exp (-a) * (Real.sin (θ / 2)) ^ 2 := by
      have hA : 4 * (49 / 50 : ℝ) ≤ 4 * Real.exp (-a) := by linarith
      exact mul_le_mul hA hsin_sq (sq_nonneg _) (by positivity)
    have h2 : ((3 / 5) * θ) ^ 2 ≤ 4 * (49 / 50 : ℝ) * (θ / Real.pi) ^ 2 := by
      rw [div_pow, mul_div_assoc', le_div_iff₀ (sq_pos_of_pos Real.pi_pos)]
      nlinarith [sq_nonneg θ]
    nlinarith [sq_nonneg (1 - Real.exp (-a))]
  nlinarith [norm_nonneg z]

private lemma norm_one_sub_exp_neg_add_ge {a θ : ℝ}
    (ha0 : 0 ≤ a) (ha : a ≤ 1 / 50) (hθ0 : 0 ≤ θ) (hθ : θ ≤ Real.pi) :
    (3 / 5) * θ ≤ ‖1 - Complex.exp (-((a : ℂ)) + (θ : ℂ) * I)‖ := by
  have hconj : 1 - Complex.exp (-((a : ℂ)) + (θ : ℂ) * I) =
      starRingEnd ℂ (1 - Complex.exp (-((a : ℂ)) - (θ : ℂ) * I)) := by
    rw [map_sub, map_one, ← Complex.exp_conj]
    congr 2; simp [Complex.conj_ofReal]
  rw [hconj, Complex.norm_conj]
  exact norm_one_sub_exp_neg_sub_ge ha0 ha hθ0 hθ

/-! ### 3. Sharp Pole-Free Identities & `1/γ`-Weighted Kernel/Derivative Bounds on `[1, H]` -/

/-- Exact formula for `gvKm_pos` whenever `1 - exp(-2π s / H) ≠ 0`. -/
private lemma gvKm_pos_eq_formula' {σ H : ℝ} (hH : 0 < H) {s : ℂ} (hs : s ≠ 0)
    (hE : 1 - Complex.exp (-2 * (Real.pi : ℂ) * s / (H : ℂ)) ≠ 0) :
    gvKm_pos σ H s =
      (2 * (Real.pi : ℂ) / (H : ℂ)) * (1 + I * s / (H : ℂ)) *
        Complex.exp (-2 * (Real.pi : ℂ) * s / (H : ℂ)) /
        (1 - Complex.exp (-2 * (Real.pi : ℂ) * s / (H : ℂ))) -
      (I / (H : ℂ)) * (bernNeg (2 * Real.pi * σ / H) : ℂ) := by
  have hkm : gvKm_pos σ H s =
      gvKM_pos σ H s - 2 * (Real.pi : ℂ) / (H : ℂ) -
        2 * (Real.pi : ℂ) * I / (H : ℂ) ^ 2 * (s - (σ : ℂ)) := by
    unfold gvKm_pos gvKM_pos gvAm gvBm; ring
  rw [hkm, gvKM_pos_eq_formula hH hs]
  have hbn : (bernPos (2 * Real.pi * σ / H) : ℂ) =
      ((2 * Real.pi * σ / H : ℝ) : ℂ) + (bernNeg (2 * Real.pi * σ / H) : ℂ) := by
    exact_mod_cast bernPos_eq_add_bernNeg (2 * Real.pi * σ / H)
  rw [hbn]
  have hHC : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  set e : ℂ := Complex.exp (-2 * (Real.pi : ℂ) * s / (H : ℂ))
  have h1e : 1 - e ≠ 0 := hE
  have hcast : ((2 * Real.pi * σ / H : ℝ) : ℂ) = 2 * (Real.pi : ℂ) * (σ : ℂ) / (H : ℂ) := by push_cast; ring
  rw [hcast]
  field_simp [hHC, h1e]
  ring

/-- Shifted complex Bernoulli coordinate `v(γ) = π/H - 2π i (1 - γ/H)` near the upper cutoff `γ = H`. -/
private def gvShiftCoord (H γ : ℝ) : ℂ :=
  ((Real.pi / H : ℝ) : ℂ) - (((2 * Real.pi * (1 - γ / H) : ℝ) : ℂ)) * I

private lemma gvShiftCoord_ne_zero {H : ℝ} (hH : 0 < H) (γ : ℝ) :
    gvShiftCoord H γ ≠ 0 := by
  intro h0
  have := congrArg Complex.re h0
  simp [gvShiftCoord] at this
  have : 0 < Real.pi / H := div_pos Real.pi_pos hH
  linarith

private lemma exp_neg_gvShiftCoord {H : ℝ} (hH : 0 < H) (γ : ℝ) :
    Complex.exp (-2 * (Real.pi : ℂ) * ((1 / 2 : ℂ) + (γ : ℂ) * I) / (H : ℂ)) =
      Complex.exp (-gvShiftCoord H γ) := by
  have hHC : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  have harg : -2 * (Real.pi : ℂ) * ((1 / 2 : ℂ) + (γ : ℂ) * I) / (H : ℂ) =
      -gvShiftCoord H γ + (-(2 * Real.pi * I)) := by
    dsimp only [gvShiftCoord]; push_cast; field_simp [hHC]; ring
  rw [harg, Complex.exp_add]
  have hper : Complex.exp (-(2 * (Real.pi : ℂ) * I)) = 1 := by
    rw [Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  rw [hper, mul_one]

private lemma gvKM_pos_eq_cBernPos_shift {σ H : ℝ} (hH : 0 < H) (γ : ℝ) :
    gvKM_pos σ H ((1 / 2 : ℂ) + (γ : ℂ) * I) =
      (I / (H : ℂ)) * (cBernPos (gvShiftCoord H γ) - (bernPos (2 * Real.pi * σ / H) : ℂ)) := by
  have hs0 : ((1 / 2 : ℂ) + (γ : ℂ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hHC : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  rw [gvKM_pos_eq_formula hH hs0, exp_neg_gvShiftCoord hH γ,
    cBernPos_eq_of_ne (gvShiftCoord_ne_zero hH γ)]
  have hnum : (2 * (Real.pi : ℂ) / (H : ℂ)) * (1 + I * ((1 / 2 : ℂ) + (γ : ℂ) * I) / (H : ℂ)) =
      (I / (H : ℂ)) * gvShiftCoord H γ := by
    dsimp only [gvShiftCoord]; push_cast
    field_simp [hHC]; ring_nf; rw [Complex.I_sq]; ring
  rw [hnum]; ring

private lemma gvKm_pos_eq_cBernPos_shift {σ H : ℝ} (hH : 0 < H) (γ : ℝ)
    (hE : 1 - Complex.exp (-2 * (Real.pi : ℂ) * ((1 / 2 : ℂ) + (γ : ℂ) * I) / (H : ℂ)) ≠ 0) :
    gvKm_pos σ H ((1 / 2 : ℂ) + (γ : ℂ) * I) =
      (I / (H : ℂ)) * (Complex.exp (-gvShiftCoord H γ) * cBernPos (gvShiftCoord H γ) -
        (bernNeg (2 * Real.pi * σ / H) : ℂ)) := by
  have hs0 : ((1 / 2 : ℂ) + (γ : ℂ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hHC : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  rw [gvKm_pos_eq_formula' hH hs0 hE, exp_neg_gvShiftCoord hH γ,
    cBernPos_eq_of_ne (gvShiftCoord_ne_zero hH γ)]
  have hnum : (2 * (Real.pi : ℂ) / (H : ℂ)) * (1 + I * ((1 / 2 : ℂ) + (γ : ℂ) * I) / (H : ℂ)) =
      (I / (H : ℂ)) * gvShiftCoord H γ := by
    dsimp only [gvShiftCoord]; push_cast
    field_simp [hHC]; ring_nf; rw [Complex.I_sq]; ring
  rw [hnum]; ring

set_option maxHeartbeats 600000 in
/-- Core pointwise value and derivative bounds for `gvKM_pos` and `gvKm_pos` along `s = 1/2 + iγ`,
    for all `γ ∈ [1, H]`, `0 < σ ≤ 2`, `200 ≤ H`. -/
private lemma gvK_weighted_bounds {σ H γ : ℝ}
    (hσ1 : 0 < σ) (hσ2 : σ ≤ 2) (hH : 200 ≤ H) (hγ1 : 1 ≤ γ) (hγH : γ ≤ H) :
    let sLine : ℝ → ℂ := fun r => (1 / 2 : ℂ) + (r : ℂ) * I
    (‖gvKM_pos σ H (sLine γ)‖ ≤ 2 / γ + 2 / H ∧
      ∃ dK : ℂ, HasDerivAt (fun r => gvKM_pos σ H (sLine r)) dK γ ∧
        ‖dK‖ ≤ 4 / γ ^ 2 + 200 / H ^ 2) ∧
    (‖gvKm_pos σ H (sLine γ)‖ ≤ 2 / γ + 2 / H ∧
      ∃ dK : ℂ, HasDerivAt (fun r => gvKm_pos σ H (sLine r)) dK γ ∧
        ‖dK‖ ≤ 4 / γ ^ 2 + 200 / H ^ 2) := by
  intro sLine
  have hHpos : 0 < H := by linarith
  have hγpos : 0 < γ := by linarith
  have hHC : (H : ℂ) ≠ 0 := by exact_mod_cast hHpos.ne'
  have hpi_lt : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have ha_pos : 0 < Real.pi / H := div_pos Real.pi_pos hHpos
  have ha_le : Real.pi / H ≤ 1 / 50 := by
    rw [div_le_div_iff₀ hHpos (by norm_num)]; linarith
  set z : ℂ := sLine γ
  set E : ℂ := 1 - Complex.exp (-2 * (Real.pi : ℂ) * z / (H : ℂ))
  have hsLine_ne0 : ∀ r : ℝ, sLine r ≠ 0 := fun r h => by
    have := congrArg Complex.re h; simp [sLine] at this
  have hsLine_deriv : ∀ r : ℝ, HasDerivAt sLine I r := fun r => by
    have hof : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) r := Complex.ofRealCLM.hasDerivAt
    have h : HasDerivAt (fun u : ℝ => (1 / 2 : ℂ) + (u : ℂ) * I) (1 * I) r :=
      (hof.mul_const I).const_add (1 / 2 : ℂ)
    simpa [sLine] using h
  have hexp_re : (-2 * (Real.pi : ℂ) * z / (H : ℂ)).re = -(Real.pi / H) := by
    have hrew : -2 * (Real.pi : ℂ) * z / (H : ℂ) =
        ((-(Real.pi / H) : ℝ) : ℂ) + (((-2 * Real.pi * γ / H : ℝ) : ℂ)) * I := by
      dsimp only [z, sLine]; push_cast; field_simp [hHC]; ring
    rw [hrew]; simp
  have hexp_norm : ‖Complex.exp (-2 * (Real.pi : ℂ) * z / (H : ℂ))‖ = Real.exp (-(Real.pi / H)) := by
    rw [Complex.norm_exp, hexp_re]
  have hexp_lt1 : ‖Complex.exp (-2 * (Real.pi : ℂ) * z / (H : ℂ))‖ < 1 := by
    rw [hexp_norm]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have hE_ne : E ≠ 0 := by
    intro h0
    have heq : Complex.exp (-2 * (Real.pi : ℂ) * z / (H : ℂ)) = 1 := by
      dsimp only [E] at h0; exact (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at hexp_lt1; linarith
  -- Bernoulli constant bounds `‖(I/H) * b_+(2πσ/H)‖ ≤ 2/H` and `‖(I/H) * b_-(2πσ/H)‖ ≤ 1/H`
  have haσ_pos : 0 < 2 * Real.pi * σ / H := by positivity
  have haσ_le1 : 2 * Real.pi * σ / H ≤ 1 := by
    rw [div_le_one hHpos]; nlinarith
  have hbPos_le2 : bernPos (2 * Real.pi * σ / H) ≤ 2 := by
    nlinarith [bernPos_sub_one_le haσ_pos haσ_le1]
  have hbPos_nn : 0 ≤ bernPos (2 * Real.pi * σ / H) :=
    (lt_trans zero_lt_one (one_lt_bernPos haσ_pos)).le
  have hbNeg_nn : 0 ≤ bernNeg (2 * Real.pi * σ / H) := (bernNeg_pos haσ_pos.le).le
  have hbNeg_le1 : bernNeg (2 * Real.pi * σ / H) ≤ 1 := (bernNeg_lt_one haσ_pos).le
  have hBpos_norm : ‖(I / (H : ℂ)) * (bernPos (2 * Real.pi * σ / H) : ℂ)‖ ≤ 2 / H := by
    rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hHpos, abs_of_nonneg hbPos_nn,
      one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hbPos_le2 hHpos.le
  have hBneg_norm : ‖(I / (H : ℂ)) * (bernNeg (2 * Real.pi * σ / H) : ℂ)‖ ≤ 1 / H := by
    rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hHpos, abs_of_nonneg hbNeg_nn,
      one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hbNeg_le1 hHpos.le
  -- Quotient-rule derivative of `gvKM_pos σ H (sLine r)` at `r = γ`
  set num' : ℂ := (2 * (Real.pi : ℂ) / (H : ℂ)) * (I * I / (H : ℂ))
  set den' : ℂ := -(Complex.exp (-2 * (Real.pi : ℂ) * z / (H : ℂ)) * (-2 * (Real.pi : ℂ) * I / (H : ℂ)))
  set dKM : ℂ := (num' * E - (2 * (Real.pi : ℂ) / (H : ℂ) * (1 + I * z / (H : ℂ))) * den') / E ^ 2
  have hDerivM : HasDerivAt (fun r : ℝ => gvKM_pos σ H (sLine r)) dKM γ := by
    have hNum : HasDerivAt (fun r : ℝ => (2 * (Real.pi : ℂ) / (H : ℂ)) * (1 + I * sLine r / (H : ℂ)))
        num' γ := by
      have h1 : HasDerivAt (fun r : ℝ => 1 + I * sLine r / (H : ℂ)) (I * I / (H : ℂ)) γ :=
        (((hsLine_deriv γ).const_mul I).div_const (H : ℂ)).const_add 1
      exact h1.const_mul _
    have hDen : HasDerivAt (fun r : ℝ => 1 - Complex.exp (-2 * (Real.pi : ℂ) * sLine r / (H : ℂ)))
        den' γ := by
      have harg : HasDerivAt (fun r : ℝ => -2 * (Real.pi : ℂ) * sLine r / (H : ℂ))
          (-2 * (Real.pi : ℂ) * I / (H : ℂ)) γ :=
        ((hsLine_deriv γ).const_mul (-2 * (Real.pi : ℂ))).div_const (H : ℂ)
      have hexp : HasDerivAt (fun r : ℝ => Complex.exp (-2 * (Real.pi : ℂ) * sLine r / (H : ℂ)))
          (Complex.exp (-2 * (Real.pi : ℂ) * z / (H : ℂ)) * (-2 * (Real.pi : ℂ) * I / (H : ℂ))) γ :=
        (Complex.hasDerivAt_exp _).comp γ harg
      have hsub : HasDerivAt (fun r : ℝ => 1 - Complex.exp (-2 * (Real.pi : ℂ) * sLine r / (H : ℂ)))
          (0 - Complex.exp (-2 * (Real.pi : ℂ) * z / (H : ℂ)) * (-2 * (Real.pi : ℂ) * I / (H : ℂ))) γ :=
        (hasDerivAt_const γ (1 : ℂ)).sub hexp
      simpa [den'] using hsub
    have hDeriv0 := (hNum.div hDen hE_ne).sub_const ((I / (H : ℂ)) * (bernPos (2 * Real.pi * σ / H) : ℂ))
    exact hDeriv0.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r => gvKM_pos_eq_formula hHpos (hsLine_ne0 r))
  -- Derivative of `gvKm_pos σ H (sLine r)` differs by `+ 2π / H²` (`‖·‖ ≤ 7 / H²`)
  have hDerivm : HasDerivAt (fun r : ℝ => gvKm_pos σ H (sLine r))
      (dKM - 2 * (Real.pi : ℂ) * I / (H : ℂ) ^ 2 * I) γ := by
    have hEq : (fun r : ℝ => gvKm_pos σ H (sLine r)) = fun r =>
        gvKM_pos σ H (sLine r) - 2 * (Real.pi : ℂ) / (H : ℂ) -
          2 * (Real.pi : ℂ) * I / (H : ℂ) ^ 2 * (sLine r - (σ : ℂ)) := by
      ext r; unfold gvKm_pos gvKM_pos gvAm gvBm; ring
    rw [hEq]
    exact (hDerivM.sub_const _).sub (((hsLine_deriv γ).sub_const (σ : ℂ)).const_mul _)
  have hdm_diff : ‖2 * (Real.pi : ℂ) * I / (H : ℂ) ^ 2 * I‖ ≤ 7 / H ^ 2 := by
    rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, mul_one, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hHpos]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg H)
  have h2piH : ‖(2 * (Real.pi : ℂ) / (H : ℂ))‖ = 2 * Real.pi / H := by
    rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hHpos]
  have hnum'_norm : ‖num'‖ = 2 * Real.pi / H ^ 2 := by
    dsimp only [num']
    rw [norm_mul, h2piH, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hHpos]
    ring
  have hden'_norm : ‖den'‖ ≤ 2 * Real.pi / H := by
    dsimp only [den']
    rw [norm_neg, norm_mul, norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, abs_of_pos hHpos, Complex.norm_I, mul_one]
    exact mul_le_of_le_one_left (by positivity) hexp_lt1.le
  have hdKM_split : dKM =
      num' / E - ((2 * (Real.pi : ℂ) / (H : ℂ)) * (1 + I * z / (H : ℂ)) * den') / E ^ 2 := by
    dsimp only [dKM]; field_simp [hE_ne]
  -- Prove the sharper `‖gvKM_pos‖ ≤ 2/γ + 2/H`, `‖gvKm_pos‖ ≤ 2/γ + 2/H`, `‖dKM‖ ≤ 4/γ² + 190/H²`
  have hMain : ‖gvKM_pos σ H z‖ ≤ 2 / γ + 2 / H ∧
      ‖gvKm_pos σ H z‖ ≤ 2 / γ + 2 / H ∧
      ‖dKM‖ ≤ 4 / γ ^ 2 + 190 / H ^ 2 := by
    rcases le_or_gt γ (H / 2) with hReg1 | hReg2
    · -- REGIME 1: `1 ≤ γ ≤ H / 2`, `θ = 2π γ / H ∈ (0, π]`
      have hE_eq : E = 1 - Complex.exp (-((Real.pi / H : ℝ) : ℂ) - ((2 * Real.pi * γ / H : ℝ) : ℂ) * I) := by
        dsimp only [E, z, sLine]; congr 2; push_cast; field_simp [hHC]; ring
      have hθ0 : 0 ≤ 2 * Real.pi * γ / H := by positivity
      have hθ_le : 2 * Real.pi * γ / H ≤ Real.pi := by
        rw [div_le_iff₀ hHpos]; nlinarith [Real.pi_pos]
      have hE_ge : (6 * Real.pi / 5) * (γ / H) ≤ ‖E‖ := by
        rw [hE_eq]
        have h := norm_one_sub_exp_neg_sub_ge ha_pos.le ha_le hθ0 hθ_le
        calc (6 * Real.pi / 5) * (γ / H) = (3 / 5) * (2 * Real.pi * γ / H) := by ring
          _ ≤ _ := h
      have hinvE : 1 / ‖E‖ ≤ (5 / (6 * Real.pi)) * (H / γ) := by
        have hpos : 0 < (6 * Real.pi / 5) * (γ / H) := by positivity
        have h := one_div_le_one_div_of_le hpos hE_ge
        calc 1 / ‖E‖ ≤ 1 / ((6 * Real.pi / 5) * (γ / H)) := h
          _ = (5 / (6 * Real.pi)) * (H / γ) := by field_simp [Real.pi_ne_zero, hHpos.ne', hγpos.ne']
      have h1z : ‖1 + I * z / (H : ℂ)‖ ≤ 101 / 100 := by
        have heq : 1 + I * z / (H : ℂ) = (((1 - γ / H : ℝ) : ℂ)) + (((1 / (2 * H) : ℝ) : ℂ)) * I := by
          dsimp only [z, sLine]; push_cast; field_simp [hHC]; ring_nf; rw [Complex.I_sq]; ring
        rw [heq]
        have hreim := Complex.norm_le_abs_re_add_abs_im
          ((((1 - γ / H : ℝ) : ℂ)) + (((1 / (2 * H) : ℝ) : ℂ)) * I)
        have hre1 : ((((1 - γ / H : ℝ) : ℂ)) + (((1 / (2 * H) : ℝ) : ℂ)) * I).re = 1 - γ / H := by simp
        have him1 : ((((1 - γ / H : ℝ) : ℂ)) + (((1 / (2 * H) : ℝ) : ℂ)) * I).im = 1 / (2 * H) := by simp
        rw [hre1, him1] at hreim
        have hγH : γ / H ≤ 1 := (div_le_one hHpos).mpr hγH
        have hγH0 : 0 ≤ γ / H := div_nonneg hγpos.le hHpos.le
        have h12H : 1 / (2 * H) ≤ 1 / 100 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        rw [abs_of_nonneg (by linarith), abs_of_pos (by positivity)] at hreim
        linarith
      have hcore : ‖(2 * (Real.pi : ℂ) / (H : ℂ)) * (1 + I * z / (H : ℂ)) / E‖ ≤ 2 / γ := by
        rw [norm_div, norm_mul, h2piH, div_eq_mul_inv]
        have h1 : (2 * Real.pi / H) * ‖1 + I * z / (H : ℂ)‖ ≤ (2 * Real.pi / H) * (6 / 5) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h2 := mul_le_mul h1 (by simpa [one_div] using hinvE) (by positivity) (by positivity)
        calc (2 * Real.pi / H) * ‖1 + I * z / (H : ℂ)‖ * ‖E‖⁻¹
            ≤ (2 * Real.pi / H) * (6 / 5) * ((5 / (6 * Real.pi)) * (H / γ)) := h2
          _ = 2 / γ := by field_simp [Real.pi_ne_zero, hHpos.ne', hγpos.ne']
      refine ⟨?_, ?_, ?_⟩
      · rw [gvKM_pos_eq_formula hHpos (hsLine_ne0 γ)]
        exact (norm_sub_le _ _).trans (add_le_add hcore hBpos_norm)
      · rw [gvKm_pos_eq_formula' hHpos (hsLine_ne0 γ) hE_ne]
        have hcorem : ‖(2 * (Real.pi : ℂ) / (H : ℂ)) * (1 + I * z / (H : ℂ)) *
              Complex.exp (-2 * (Real.pi : ℂ) * z / (H : ℂ)) / E‖ ≤ 2 / γ := by
          rw [mul_div_right_comm, norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) hexp_lt1.le).trans hcore
        have hB1 : 1 / H ≤ 2 / H := div_le_div_of_nonneg_right (by norm_num) hHpos.le
        exact (norm_sub_le _ _).trans (add_le_add hcorem (hBneg_norm.trans hB1))
      · rw [hdKM_split]
        have ht1 : ‖num' / E‖ ≤ 5 / (6 * γ ^ 2) := by
          rw [norm_div, hnum'_norm, div_eq_mul_inv]
          have h1 : (2 * Real.pi / H ^ 2) * ‖E‖⁻¹ ≤
              (2 * Real.pi / H ^ 2) * ((5 / (6 * Real.pi)) * (H / γ)) :=
            mul_le_mul_of_nonneg_left (by simpa [one_div] using hinvE) (by positivity)
          have h2 : (2 * Real.pi / H ^ 2) * ((5 / (6 * Real.pi)) * (H / γ)) = 5 / (3 * H * γ) := by
            field_simp [Real.pi_ne_zero, hHpos.ne', hγpos.ne']; ring
          have h3 : 5 / (3 * H * γ) ≤ 5 / (6 * γ ^ 2) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          linarith
        have ht2 : ‖((2 * (Real.pi : ℂ) / (H : ℂ)) * (1 + I * z / (H : ℂ)) * den') / E ^ 2‖ ≤
            101 / (36 * γ ^ 2) := by
          rw [norm_div, norm_mul, norm_mul, norm_pow, h2piH, div_eq_mul_inv, ← inv_pow]
          have hinv2 : (‖E‖⁻¹) ^ 2 ≤ ((5 / (6 * Real.pi)) * (H / γ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by simpa [one_div] using hinvE) 2
          have hnum_le : 2 * Real.pi / H * ‖1 + I * z / (H : ℂ)‖ * ‖den'‖ ≤
              2 * Real.pi / H * (101 / 100) * (2 * Real.pi / H) := by
            have h1 := mul_le_mul_of_nonneg_left h1z (by positivity : 0 ≤ 2 * Real.pi / H)
            exact mul_le_mul h1 hden'_norm (norm_nonneg _) (by positivity)
          calc (2 * Real.pi / H * ‖1 + I * z / (H : ℂ)‖ * ‖den'‖) * (‖E‖⁻¹) ^ 2
              ≤ (2 * Real.pi / H * (101 / 100) * (2 * Real.pi / H)) *
                  ((5 / (6 * Real.pi)) * (H / γ)) ^ 2 :=
                mul_le_mul hnum_le hinv2 (by positivity) (by positivity)
            _ = 101 / (36 * γ ^ 2) := by
                field_simp [Real.pi_ne_zero, hHpos.ne', hγpos.ne']; ring
        have hsum : 5 / (6 * γ ^ 2) + 101 / (36 * γ ^ 2) ≤ 4 / γ ^ 2 := by
          have : 5 / (6 * γ ^ 2) + 101 / (36 * γ ^ 2) = 131 / (36 * γ ^ 2) := by ring
          rw [this, div_le_div_iff₀ (by positivity) (sq_pos_of_pos hγpos)]
          nlinarith [sq_pos_of_pos hγpos]
        have hnn : 0 ≤ 190 / H ^ 2 := by positivity
        exact (norm_sub_le _ _).trans (by linarith)
    · -- REGIME 2: `H / 2 < γ ≤ H`, use shifted Bernoulli coordinate `v = gvShiftCoord H γ`
      set v : ℂ := gvShiftCoord H γ
      have hv_ne : v ≠ 0 := gvShiftCoord_ne_zero hHpos γ
      have hexp_v_le1 : ‖Complex.exp (-v)‖ ≤ 1 := by
        rw [← exp_neg_gvShiftCoord hHpos γ]; exact hexp_lt1.le
      have h2H_le_2γ : 2 / H ≤ 2 / γ :=
        div_le_div_of_nonneg_left (by norm_num) hγpos hγH
      have h42H : 4 / H = 2 / H + 2 / H := by ring
      rcases le_or_gt ‖v‖ (1 / 5) with hv_small | hv_large
      · -- Subcase 2a: `‖v‖ ≤ 1/5 < 1/4` (reuses `norm_cBernDenom_ge_half` & `norm_cBernPos_sub_le`!)
        have hcB_le2 : ‖cBernPos v‖ ≤ 2 := by
          have hden := norm_cBernDenom_ge_half (by linarith : ‖v‖ ≤ 1 / 4)
          rw [cBernPos, norm_inv]
          calc ‖cBernDenom v‖⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hden
            _ = 2 := by norm_num
        refine ⟨?_, ?_, ?_⟩
        · rw [gvKM_pos_eq_cBernPos_shift hHpos γ]
          change ‖(I / (H : ℂ)) * (cBernPos v - (bernPos (2 * Real.pi * σ / H) : ℂ))‖ ≤ 2 / γ + 2 / H
          rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hHpos]
          have hsub : ‖cBernPos v - (bernPos (2 * Real.pi * σ / H) : ℂ)‖ ≤ 4 := by
            have h1 := norm_sub_le (cBernPos v) (bernPos (2 * Real.pi * σ / H) : ℂ)
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hbPos_nn] at h1
            linarith
          have h4 : (1 / H) * ‖cBernPos v - (bernPos (2 * Real.pi * σ / H) : ℂ)‖ ≤ 4 / H := by
            calc (1 / H) * ‖cBernPos v - (bernPos (2 * Real.pi * σ / H) : ℂ)‖
                ≤ (1 / H) * 4 := mul_le_mul_of_nonneg_left hsub (by positivity)
              _ = 4 / H := by ring
          linarith
        · rw [gvKm_pos_eq_cBernPos_shift hHpos γ hE_ne]
          change ‖(I / (H : ℂ)) * (Complex.exp (-v) * cBernPos v - (bernNeg (2 * Real.pi * σ / H) : ℂ))‖ ≤ 2 / γ + 2 / H
          rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hHpos]
          have hsub : ‖Complex.exp (-v) * cBernPos v - (bernNeg (2 * Real.pi * σ / H) : ℂ)‖ ≤ 3 := by
            have h1 := norm_sub_le (Complex.exp (-v) * cBernPos v) (bernNeg (2 * Real.pi * σ / H) : ℂ)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hbNeg_nn] at h1
            have hm : ‖Complex.exp (-v)‖ * ‖cBernPos v‖ ≤ 2 :=
              (mul_le_of_le_one_left (norm_nonneg _) hexp_v_le1).trans hcB_le2
            linarith
          have h3 : (1 / H) * ‖Complex.exp (-v) * cBernPos v - (bernNeg (2 * Real.pi * σ / H) : ℂ)‖ ≤ 3 / H := by
            calc (1 / H) * ‖Complex.exp (-v) * cBernPos v - (bernNeg (2 * Real.pi * σ / H) : ℂ)‖
                ≤ (1 / H) * 3 := mul_le_mul_of_nonneg_left hsub (by positivity)
              _ = 3 / H := by ring
          have h34 : 3 / H ≤ 4 / H := div_le_div_of_nonneg_right (by norm_num) hHpos.le
          linarith
        · -- Bound `‖dKM‖ ≤ 16π / H² ≤ 190 / H²` via `HasDerivAt.tendsto_slope_zero_right` + `norm_cBernPos_sub_le`!
          have htend : Tendsto (fun h : ℝ => ‖h⁻¹ • (gvKM_pos σ H (sLine (γ + h)) - gvKM_pos σ H (sLine γ))‖)
              (𝓝[>] (0 : ℝ)) (𝓝 ‖dKM‖) :=
            (continuous_norm.continuousAt.tendsto).comp hDerivM.tendsto_slope_zero_right
          have hδ_pos : (0 : ℝ) < H / 1000 := by positivity
          have hev : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
              ‖h⁻¹ • (gvKM_pos σ H (sLine (γ + h)) - gvKM_pos σ H (sLine γ))‖ ≤ 16 * Real.pi / H ^ 2 := by
            filter_upwards [Ioo_mem_nhdsGT hδ_pos] with h hh
            have hh0 : 0 < h := hh.1
            have hhδ : h < H / 1000 := hh.2
            have hv_diff : gvShiftCoord H (γ + h) - v = (((2 * Real.pi * h / H : ℝ) : ℂ)) * I := by
              dsimp only [v, gvShiftCoord]; push_cast; field_simp [hHC]; ring
            have hv_diff_norm : ‖gvShiftCoord H (γ + h) - v‖ = 2 * Real.pi * h / H := by
              rw [hv_diff, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
                abs_of_pos (by positivity)]
            have hv_h_le : ‖gvShiftCoord H (γ + h)‖ ≤ 1 / 4 := by
              have htri : ‖gvShiftCoord H (γ + h)‖ ≤ ‖v‖ + ‖gvShiftCoord H (γ + h) - v‖ := by
                simpa [add_sub_cancel] using norm_add_le v (gvShiftCoord H (γ + h) - v)
              have hsm : 2 * Real.pi * h / H ≤ 1 / 20 := by
                rw [div_le_div_iff₀ hHpos (by norm_num)]
                nlinarith [Real.pi_pos]
              linarith
            have hf_diff : gvKM_pos σ H (sLine (γ + h)) - gvKM_pos σ H (sLine γ) =
                (I / (H : ℂ)) * (cBernPos (gvShiftCoord H (γ + h)) - cBernPos v) := by
              rw [gvKM_pos_eq_cBernPos_shift hHpos (γ + h), gvKM_pos_eq_cBernPos_shift hHpos γ]; ring
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh0, hf_diff, norm_mul, norm_div,
              Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hHpos]
            have hlip := norm_cBernPos_sub_le hv_h_le (by linarith : ‖v‖ ≤ 1 / 4)
            rw [hv_diff_norm] at hlip
            calc h⁻¹ * (1 / H * ‖cBernPos (gvShiftCoord H (γ + h)) - cBernPos v‖)
                ≤ h⁻¹ * (1 / H * (8 * (2 * Real.pi * h / H))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlip (by positivity)) (by positivity)
              _ = 16 * Real.pi / H ^ 2 := by field_simp [hh0.ne', hHpos.ne']; ring
          have hdKM_le : ‖dKM‖ ≤ 16 * Real.pi / H ^ 2 := le_of_tendsto htend hev
          have h190 : 16 * Real.pi / H ^ 2 ≤ 190 / H ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (sq_nonneg H)
          have hnn : 0 ≤ 4 / γ ^ 2 := by positivity
          linarith
      · -- Subcase 2b: `1/5 < ‖v‖`, `θ = 2π(1 - γ/H) ∈ [0, π]`
        set θ : ℝ := 2 * Real.pi * (1 - γ / H)
        have hθ0 : 0 ≤ θ := by
          have : γ / H ≤ 1 := (div_le_one hHpos).mpr hγH
          dsimp only [θ]; nlinarith [Real.pi_pos]
        have hθ_le : θ ≤ Real.pi := by
          have : 1 / 2 ≤ γ / H := by rw [div_le_div_iff₀ (by norm_num) hHpos]; linarith
          dsimp only [θ]; nlinarith [Real.pi_pos]
        have hv_norm_le : ‖v‖ ≤ Real.pi / H + θ := by
          have hreim := Complex.norm_le_abs_re_add_abs_im v
          have hre : v.re = Real.pi / H := by simp [v, gvShiftCoord]
          have him : v.im = -θ := by simp [v, gvShiftCoord, θ]
          rw [hre, him, abs_neg, abs_of_pos ha_pos, abs_of_nonneg hθ0] at hreim
          exact hreim
        have hθ_ge : (9 / 10) * ‖v‖ ≤ θ := by linarith
        have hE_eq_v : E = 1 - Complex.exp (-((Real.pi / H : ℝ) : ℂ) + (θ : ℂ) * I) := by
          dsimp only [E]; rw [exp_neg_gvShiftCoord hHpos γ]
          congr 2; dsimp only [v, gvShiftCoord, θ]; push_cast; ring
        have hE_ge_v : (1 / 2) * ‖v‖ ≤ ‖E‖ := by
          rw [hE_eq_v]
          have h := norm_one_sub_exp_neg_add_ge ha_pos.le ha_le hθ0 hθ_le
          linarith
        have hv_pos : 0 < ‖v‖ := by linarith
        have hinvE : 1 / ‖E‖ ≤ 2 / ‖v‖ := by
          have h := one_div_le_one_div_of_le (by positivity : 0 < (1 / 2) * ‖v‖) hE_ge_v
          calc 1 / ‖E‖ ≤ 1 / ((1 / 2) * ‖v‖) := h
            _ = 2 / ‖v‖ := by field_simp [hv_pos.ne']
        have hcB_le2 : ‖cBernPos v‖ ≤ 2 := by
          rw [cBernPos_eq_of_ne hv_ne]
          have heqE : 1 - Complex.exp (-v) = E := by
            dsimp only [E]; rw [exp_neg_gvShiftCoord hHpos γ]
          rw [heqE, norm_div, div_le_iff₀ (norm_pos_iff.mpr hE_ne)]
          linarith
        refine ⟨?_, ?_, ?_⟩
        · rw [gvKM_pos_eq_cBernPos_shift hHpos γ]
          change ‖(I / (H : ℂ)) * (cBernPos v - (bernPos (2 * Real.pi * σ / H) : ℂ))‖ ≤ 2 / γ + 2 / H
          rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hHpos]
          have hsub : ‖cBernPos v - (bernPos (2 * Real.pi * σ / H) : ℂ)‖ ≤ 4 := by
            have h1 := norm_sub_le (cBernPos v) (bernPos (2 * Real.pi * σ / H) : ℂ)
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hbPos_nn] at h1
            linarith
          have h4 : (1 / H) * ‖cBernPos v - (bernPos (2 * Real.pi * σ / H) : ℂ)‖ ≤ 4 / H := by
            calc (1 / H) * ‖cBernPos v - (bernPos (2 * Real.pi * σ / H) : ℂ)‖
                ≤ (1 / H) * 4 := mul_le_mul_of_nonneg_left hsub (by positivity)
              _ = 4 / H := by ring
          linarith
        · rw [gvKm_pos_eq_cBernPos_shift hHpos γ hE_ne]
          change ‖(I / (H : ℂ)) * (Complex.exp (-v) * cBernPos v - (bernNeg (2 * Real.pi * σ / H) : ℂ))‖ ≤ 2 / γ + 2 / H
          rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hHpos]
          have hsub : ‖Complex.exp (-v) * cBernPos v - (bernNeg (2 * Real.pi * σ / H) : ℂ)‖ ≤ 3 := by
            have h1 := norm_sub_le (Complex.exp (-v) * cBernPos v) (bernNeg (2 * Real.pi * σ / H) : ℂ)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hbNeg_nn] at h1
            have hm : ‖Complex.exp (-v)‖ * ‖cBernPos v‖ ≤ 2 :=
              (mul_le_of_le_one_left (norm_nonneg _) hexp_v_le1).trans hcB_le2
            linarith
          have h3 : (1 / H) * ‖Complex.exp (-v) * cBernPos v - (bernNeg (2 * Real.pi * σ / H) : ℂ)‖ ≤ 3 / H := by
            calc (1 / H) * ‖Complex.exp (-v) * cBernPos v - (bernNeg (2 * Real.pi * σ / H) : ℂ)‖
                ≤ (1 / H) * 3 := mul_le_mul_of_nonneg_left hsub (by positivity)
              _ = 3 / H := by ring
          have h34 : 3 / H ≤ 4 / H := div_le_div_of_nonneg_right (by norm_num) hHpos.le
          linarith
        · rw [hdKM_split]
          have hinv_v : 1 / ‖v‖ ≤ 5 := by
            rw [div_le_iff₀ hv_pos]; linarith
          have ht1 : ‖num' / E‖ ≤ 20 * Real.pi / H ^ 2 := by
            rw [norm_div, hnum'_norm, div_eq_mul_inv]
            calc (2 * Real.pi / H ^ 2) * ‖E‖⁻¹
                ≤ (2 * Real.pi / H ^ 2) * (2 / ‖v‖) :=
                  mul_le_mul_of_nonneg_left (by simpa [one_div] using hinvE) (by positivity)
              _ = (4 * Real.pi / H ^ 2) * (1 / ‖v‖) := by ring
              _ ≤ (4 * Real.pi / H ^ 2) * 5 := mul_le_mul_of_nonneg_left hinv_v (by positivity)
              _ = 20 * Real.pi / H ^ 2 := by ring
          have hnum_eq_v : (2 * (Real.pi : ℂ) / (H : ℂ)) * (1 + I * z / (H : ℂ)) = (I / (H : ℂ)) * v := by
            dsimp only [z, sLine, v, gvShiftCoord]; push_cast
            field_simp [hHC]; ring_nf; rw [Complex.I_sq]; ring
          have ht2 : ‖((2 * (Real.pi : ℂ) / (H : ℂ)) * (1 + I * z / (H : ℂ)) * den') / E ^ 2‖ ≤
              40 * Real.pi / H ^ 2 := by
            rw [hnum_eq_v, norm_div, norm_mul, norm_mul, norm_div, Complex.norm_I, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos hHpos, norm_pow, div_eq_mul_inv, ← inv_pow]
            have hinv2 : (‖E‖⁻¹) ^ 2 ≤ (2 / ‖v‖) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by simpa [one_div] using hinvE) 2
            have hnum_le : 1 / H * ‖v‖ * ‖den'‖ ≤ 1 / H * ‖v‖ * (2 * Real.pi / H) :=
              mul_le_mul_of_nonneg_left hden'_norm (by positivity)
            calc (1 / H * ‖v‖ * ‖den'‖) * (‖E‖⁻¹) ^ 2
                ≤ (1 / H * ‖v‖ * (2 * Real.pi / H)) * (2 / ‖v‖) ^ 2 :=
                  mul_le_mul hnum_le hinv2 (by positivity) (by positivity)
              _ = (8 * Real.pi / H ^ 2) * (1 / ‖v‖) := by field_simp [hHpos.ne', hv_pos.ne']; ring
              _ ≤ (8 * Real.pi / H ^ 2) * 5 := mul_le_mul_of_nonneg_left hinv_v (by positivity)
              _ = 40 * Real.pi / H ^ 2 := by ring
          have h2040 : 20 * Real.pi / H ^ 2 + 40 * Real.pi / H ^ 2 = 60 * Real.pi / H ^ 2 := by ring
          have h60 : 60 * Real.pi / H ^ 2 ≤ 190 / H ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (sq_nonneg H)
          have hnn : 0 ≤ 4 / γ ^ 2 := by positivity
          exact (norm_sub_le _ _).trans (by linarith)
  obtain ⟨hvM, hvm, hdM⟩ := hMain
  have h190_le : 190 / H ^ 2 ≤ 200 / H ^ 2 :=
    div_le_div_of_nonneg_right (by norm_num) (sq_nonneg H)
  have h197_le : 190 / H ^ 2 + 7 / H ^ 2 ≤ 200 / H ^ 2 := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg H)
  refine ⟨⟨hvM, dKM, hDerivM, by linarith⟩,
    ⟨hvm, dKM - 2 * (Real.pi : ℂ) * I / (H : ℂ) ^ 2 * I, hDerivm, ?_⟩⟩
  exact (norm_sub_le _ _).trans (by linarith)

/-! ### 4. `1/γ`-Weighted MVT Lipschitz Bound & Box-Sum Substitution Theorem -/

/-- `1/γ`-weighted Lipschitz bound for `e^{i γ log x} * gvKM_pos` and `gvKm_pos` on `[γ_lo, H]`
    (`1 ≤ γ_lo`). -/
theorem norm_gvTerm_sub_le_weighted {σ H x γ_lo γ₁ γ₂ : ℝ}
    (hσ1 : 0 < σ) (hσ2 : σ ≤ 2) (hH : 200 ≤ H) (hx : 1 ≤ x)
    (hlo1 : 1 ≤ γ_lo) (h1lo : γ_lo ≤ γ₁) (h1H : γ₁ ≤ H) (h2lo : γ_lo ≤ γ₂) (h2H : γ₂ ≤ H) :
    let t := Real.log x
    let L := t * (2 / γ_lo + 2 / H) + (4 / γ_lo ^ 2 + 200 / H ^ 2)
    ‖Complex.exp (((γ₁ * t : ℝ) : ℂ) * I) * gvKM_pos σ H ((1 / 2 : ℂ) + (γ₁ : ℂ) * I) -
     Complex.exp (((γ₂ * t : ℝ) : ℂ) * I) * gvKM_pos σ H ((1 / 2 : ℂ) + (γ₂ : ℂ) * I)‖ ≤
      L * |γ₁ - γ₂| ∧
    ‖Complex.exp (((γ₁ * t : ℝ) : ℂ) * I) * gvKm_pos σ H ((1 / 2 : ℂ) + (γ₁ : ℂ) * I) -
     Complex.exp (((γ₂ * t : ℝ) : ℂ) * I) * gvKm_pos σ H ((1 / 2 : ℂ) + (γ₂ : ℂ) * I)‖ ≤
      L * |γ₁ - γ₂| := by
  intro t L
  have ht_nn : 0 ≤ t := Real.log_nonneg hx
  have hlo_pos : 0 < γ_lo := by linarith
  let sLine : ℝ → ℂ := fun r => (1 / 2 : ℂ) + (r : ℂ) * I
  have hMVT : ∀ (K : ℂ → ℂ)
      (hK_b : ∀ r ∈ Set.Icc γ_lo H,
        ‖K (sLine r)‖ ≤ 2 / r + 2 / H ∧
        ∃ dK : ℂ, HasDerivAt (fun u => K (sLine u)) dK r ∧ ‖dK‖ ≤ 4 / r ^ 2 + 200 / H ^ 2),
      ‖Complex.exp (((γ₁ * t : ℝ) : ℂ) * I) * K (sLine γ₁) -
       Complex.exp (((γ₂ * t : ℝ) : ℂ) * I) * K (sLine γ₂)‖ ≤ L * |γ₁ - γ₂| := by
    intro K hK_b
    let f : ℝ → ℂ := fun r => Complex.exp (((r * t : ℝ) : ℂ) * I) * K (sLine r)
    have hderiv : ∀ r ∈ Set.Icc γ_lo H, ∃ df : ℂ, HasDerivAt f df r ∧ ‖df‖ ≤ L := by
      intro r hr
      obtain ⟨hKv, dK, hdK, hdK_le⟩ := hK_b r hr
      have hof : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) r := Complex.ofRealCLM.hasDerivAt
      have harg : HasDerivAt (fun u : ℝ => ((u * t : ℝ) : ℂ) * I) ((t : ℂ) * I) r := by
        have h : HasDerivAt (fun u : ℝ => (u : ℂ) * ((t : ℂ) * I)) (1 * ((t : ℂ) * I)) r :=
          hof.mul_const ((t : ℂ) * I)
        have hfun : (fun u : ℝ => (u : ℂ) * ((t : ℂ) * I)) = fun u => ((u * t : ℝ) : ℂ) * I := by
          ext u; push_cast; ring
        rw [hfun, one_mul] at h; exact h
      have hexp : HasDerivAt (fun u : ℝ => Complex.exp (((u * t : ℝ) : ℂ) * I))
          (Complex.exp (((r * t : ℝ) : ℂ) * I) * ((t : ℂ) * I)) r :=
        (Complex.hasDerivAt_exp _).comp r harg
      refine ⟨_, hexp.mul hdK, ?_⟩
      have hexp1 : ‖Complex.exp (((r * t : ℝ) : ℂ) * I)‖ = 1 := by
        rw [Complex.norm_exp]; simp
      have h2r : 2 / r ≤ 2 / γ_lo := div_le_div_of_nonneg_left (by norm_num) hlo_pos hr.1
      have h4r : 4 / r ^ 2 ≤ 4 / γ_lo ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hlo_pos)
          (pow_le_pow_left₀ hlo_pos.le hr.1 2)
      calc ‖Complex.exp (((r * t : ℝ) : ℂ) * I) * ((t : ℂ) * I) * K (sLine r) +
              Complex.exp (((r * t : ℝ) : ℂ) * I) * dK‖
          ≤ ‖Complex.exp (((r * t : ℝ) : ℂ) * I) * ((t : ℂ) * I) * K (sLine r)‖ +
            ‖Complex.exp (((r * t : ℝ) : ℂ) * I) * dK‖ := norm_add_le _ _
        _ = t * ‖K (sLine r)‖ + ‖dK‖ := by
            rw [norm_mul, norm_mul, norm_mul, hexp1, one_mul, norm_mul, hexp1, one_mul,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht_nn, Complex.norm_I, mul_one]
        _ ≤ t * (2 / γ_lo + 2 / H) + (4 / γ_lo ^ 2 + 200 / H ^ 2) := by
            have hK2 : ‖K (sLine r)‖ ≤ 2 / γ_lo + 2 / H := hKv.trans (add_le_add h2r le_rfl)
            have h1 := mul_le_mul_of_nonneg_left hK2 ht_nn
            linarith
    have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := deriv f) (s := Set.Icc γ_lo H) (C := L)
      (fun r hr => (Classical.choose_spec (hderiv r hr)).1.hasDerivWithinAt.congr_deriv
        ((Classical.choose_spec (hderiv r hr)).1.deriv.symm))
      (fun r hr => by
        rw [(Classical.choose_spec (hderiv r hr)).1.deriv]
        exact (Classical.choose_spec (hderiv r hr)).2)
      (convex_Icc γ_lo H) ⟨h2lo, h2H⟩ ⟨h1lo, h1H⟩
    simpa [f, Real.norm_eq_abs] using hnorm
  exact ⟨hMVT (gvKM_pos σ H) (fun r hr => (gvK_weighted_bounds hσ1 hσ2 hH (by linarith [hr.1]) hr.2).1),
    hMVT (gvKm_pos σ H) (fun r hr => (gvK_weighted_bounds hσ1 hσ2 hH (by linarith [hr.1]) hr.2).2)⟩

private lemma riemannXi_mem_support_of_zero_w {z : ℂ} (hξ : riemannXi z = 0) :
    0 < (MeromorphicOn.divisor riemannXi ⊤ z).toNat ∧
    z ∈ (MeromorphicOn.divisor riemannXi ⊤).support := by
  have hord_pos : 0 < (MeromorphicOn.divisor riemannXi ⊤ z).toNat := by
    rw [divisor_eq_analyticOrderNatAt analyticOnNhd_riemannXi]
    simp only [Int.toNat_natCast]
    have hne0 : analyticOrderAt riemannXi z ≠ 0 :=
      ((analyticOnNhd_riemannXi z (Set.mem_univ _)).analyticOrderAt_ne_zero).mpr hξ
    have hnetop : analyticOrderAt riemannXi z ≠ ⊤ := by
      rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z
        (fun w => analyticOnNhd_riemannXi w (Set.mem_univ w))]
      intro h; have := congrFun h 0; rw [riemannXi_zero] at this; norm_num at this
    have hcast := Nat.cast_analyticOrderNatAt hnetop
    by_contra h0; push Not at h0
    have hz0 : analyticOrderNatAt riemannXi z = 0 := Nat.eq_zero_of_le_zero h0
    rw [hz0, Nat.cast_zero] at hcast; exact hne0 hcast.symm
  have hsupp : z ∈ (MeromorphicOn.divisor riemannXi ⊤).support := by
    rw [Function.mem_support]; intro h0; rw [h0] at hord_pos; simp at hord_pos
  exact ⟨hord_pos, hsupp⟩

private lemma gvZeroTermM_conj_w {σ H x : ℝ} (hH : 0 < H) {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρim : ρ.im ≠ 0) :
    gvZeroTermM σ H x (starRingEnd ℂ ρ) = starRingEnd ℂ (gvZeroTermM σ H x ρ) := by
  unfold gvZeroTermM
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
  congr 1
  simp only [Complex.conj_im]
  rcases lt_or_gt_of_ne hρim with hneg | hpos
  · simp only [show 0 < -ρ.im by linarith, ↓reduceIte, show ¬ 0 < ρ.im by linarith]
    have h := gvKM_neg_conj (σ := σ) hH (show starRingEnd ℂ ρ ≠ 0 by rwa [map_ne_zero])
    simpa [Complex.conj_conj] using (congrArg (starRingEnd ℂ) h).symm
  · simp only [show ¬ 0 < -ρ.im by linarith, ↓reduceIte, hpos]
    exact gvKM_neg_conj hH hρ0

private lemma gvZeroTermm_conj_w {σ H x : ℝ} (hH : 0 < H) {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρim : ρ.im ≠ 0) :
    gvZeroTermm σ H x (starRingEnd ℂ ρ) = starRingEnd ℂ (gvZeroTermm σ H x ρ) := by
  unfold gvZeroTermm
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
  congr 1
  simp only [Complex.conj_im]
  rcases lt_or_gt_of_ne hρim with hneg | hpos
  · simp only [show 0 < -ρ.im by linarith, ↓reduceIte, show ¬ 0 < ρ.im by linarith]
    have h := gvKm_neg_conj (σ := σ) hH (show starRingEnd ℂ ρ ≠ 0 by rwa [map_ne_zero])
    simpa [Complex.conj_conj] using (congrArg (starRingEnd ℂ) h).symm
  · simp only [show ¬ 0 < -ρ.im by linarith, ↓reduceIte, hpos]
    exact gvKm_neg_conj hH hρ0

set_option maxHeartbeats 400000 in
private lemma norm_gvTerm_sub_le_unif {σ H x : ℝ} (hσ1 : 0 < σ) (hσ2 : σ ≤ 2) (hH : 200 ≤ H) (hx : 1 ≤ x)
    {γ₁ γ₂ : ℝ} (h1 : 0 ≤ γ₁) (h1H : γ₁ ≤ H) (h2 : 0 ≤ γ₂) (h2H : γ₂ ≤ H) :
    ‖Complex.exp (((γ₁ * Real.log x : ℝ) : ℂ) * I) * gvKM_pos σ H ((1 / 2 : ℂ) + (γ₁ : ℂ) * I) -
      Complex.exp (((γ₂ * Real.log x : ℝ) : ℂ) * I) * gvKM_pos σ H ((1 / 2 : ℂ) + (γ₂ : ℂ) * I)‖ ≤
      (10 * Real.log x + 70) * |γ₁ - γ₂| ∧
    ‖Complex.exp (((γ₁ * Real.log x : ℝ) : ℂ) * I) * gvKm_pos σ H ((1 / 2 : ℂ) + (γ₁ : ℂ) * I) -
      Complex.exp (((γ₂ * Real.log x : ℝ) : ℂ) * I) * gvKm_pos σ H ((1 / 2 : ℂ) + (γ₂ : ℂ) * I)‖ ≤
      (10 * Real.log x + 70) * |γ₁ - γ₂| := by
  have hHpos : 0 < H := by linarith
  have ht_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  set t : ℝ := Real.log x
  have hden_ge : ∀ γ : ℝ, Real.pi / (2 * H) ≤
      ‖1 - Complex.exp (-2 * (Real.pi : ℂ) * ((1 / 2 : ℂ) + (γ : ℂ) * I) / (H : ℂ))‖ := fun γ => by
    have hnorm_e : ‖Complex.exp (-2 * (Real.pi : ℂ) * ((1 / 2 : ℂ) + (γ : ℂ) * I) / (H : ℂ))‖ =
        Real.exp (-(Real.pi / H)) := by
      rw [Complex.norm_exp]; congr 1
      have hrew : -2 * (Real.pi : ℂ) * ((1 / 2 : ℂ) + (γ : ℂ) * I) / (H : ℂ) =
          ((-(Real.pi / H) : ℝ) : ℂ) + (((-2 * Real.pi * γ / H : ℝ) : ℂ)) * I := by
        push_cast; field_simp [show (H : ℂ) ≠ 0 by exact_mod_cast hHpos.ne']; ring
      rw [hrew]; simp
    have htri := norm_sub_norm_le (1 : ℂ)
      (Complex.exp (-2 * (Real.pi : ℂ) * ((1 / 2 : ℂ) + (γ : ℂ) * I) / (H : ℂ)))
    rw [norm_one, hnorm_e] at htri
    have hu_le1 : Real.pi / H ≤ 1 := by rw [div_le_one hHpos]; linarith [Real.pi_lt_d4]
    have h1' : 1 + Real.pi / H ≤ Real.exp (Real.pi / H) := by linarith [Real.add_one_le_exp (Real.pi / H)]
    have hinv : Real.exp (-(Real.pi / H)) ≤ 1 / (1 + Real.pi / H) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) h1'
    have halg : 1 / (1 + Real.pi / H) ≤ 1 - Real.pi / (2 * H) := by
      rw [div_le_iff₀ (by positivity)]
      have : (1 - Real.pi / (2 * H)) * (1 + Real.pi / H) =
          1 + Real.pi / (2 * H) * (1 - Real.pi / H) := by ring
      nlinarith [Real.pi_pos, div_pos Real.pi_pos hHpos]
    linarith
  let sLine : ℝ → ℂ := fun γ => (1 / 2 : ℂ) + (γ : ℂ) * I
  have hsLine_deriv : ∀ γ : ℝ, HasDerivAt sLine I γ := fun γ => by
    have hof : HasDerivAt (fun r : ℝ => (r : ℂ)) (1 : ℂ) γ := Complex.ofRealCLM.hasDerivAt
    have h : HasDerivAt (fun r : ℝ => (1 / 2 : ℂ) + (r : ℂ) * I) (1 * I) γ :=
      (hof.mul_const I).const_add (1 / 2 : ℂ)
    simpa [sLine] using h
  have hden_ne : ∀ γ : ℝ, 1 - Complex.exp (-2 * (Real.pi : ℂ) * sLine γ / (H : ℂ)) ≠ 0 := fun γ =>
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hden_ge γ))
  have hsLine_ne0 : ∀ γ : ℝ, sLine γ ≠ 0 := fun γ h => by
    have := congrArg Complex.re h; simp [sLine] at this
  have hKM_bounds : ∀ γ ∈ Set.Icc (0 : ℝ) H,
      ‖gvKM_pos σ H (sLine γ)‖ ≤ 9 ∧
      ∃ dK : ℂ, HasDerivAt (fun r => gvKM_pos σ H (sLine r)) dK γ ∧ ‖dK‖ ≤ 66 := by
    intro γ hγ
    set z : ℂ := sLine γ
    set E : ℂ := 1 - Complex.exp (-2 * (Real.pi : ℂ) * z / (H : ℂ))
    have hE_ge : Real.pi / (2 * H) ≤ ‖E‖ := hden_ge γ
    have hE_ne : E ≠ 0 := hden_ne γ
    have h1z : ‖1 + I * z / (H : ℂ)‖ ≤ 3 / 2 := by
      have heq : 1 + I * z / (H : ℂ) = (((1 - γ / H : ℝ) : ℂ)) + (((1 / (2 * H) : ℝ) : ℂ)) * I := by
        dsimp only [z, sLine]; push_cast
        have hHC : (H : ℂ) ≠ 0 := by exact_mod_cast hHpos.ne'
        field_simp [hHC]; ring_nf; rw [Complex.I_sq]; ring
      rw [heq]
      have hreim := Complex.norm_le_abs_re_add_abs_im ((((1 - γ / H : ℝ) : ℂ)) + (((1 / (2 * H) : ℝ) : ℂ)) * I)
      have hre1 : ((((1 - γ / H : ℝ) : ℂ)) + (((1 / (2 * H) : ℝ) : ℂ)) * I).re = 1 - γ / H := by simp
      have him1 : ((((1 - γ / H : ℝ) : ℂ)) + (((1 / (2 * H) : ℝ) : ℂ)) * I).im = 1 / (2 * H) := by simp
      rw [hre1, him1] at hreim
      have hγH : γ / H ≤ 1 := (div_le_one hHpos).mpr hγ.2
      have hγH0 : 0 ≤ γ / H := div_nonneg hγ.1 hHpos.le
      rw [abs_of_nonneg (by linarith), abs_of_pos (by positivity)] at hreim
      have : 1 / (2 * H) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have h2piH : ‖(2 * (Real.pi : ℂ) / (H : ℂ))‖ = 2 * Real.pi / H := by
      rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hHpos]
    have hinvE : 1 / ‖E‖ ≤ 2 * H / Real.pi := by
      have := one_div_le_one_div_of_le (by positivity : 0 < Real.pi / (2 * H)) hE_ge
      rwa [one_div_div] at this
    have hb_le : ‖(I / (H : ℂ)) * (bernPos (2 * Real.pi * σ / H) : ℂ)‖ ≤ 1 / 2 := by
      have ha : 0 < 2 * Real.pi * σ / H := by positivity
      have ha1 : 2 * Real.pi * σ / H ≤ 1 := by rw [div_le_one hHpos]; nlinarith [Real.pi_lt_d4]
      have hb2 : bernPos (2 * Real.pi * σ / H) ≤ 2 := by nlinarith [bernPos_sub_one_le ha ha1, ha, ha1]
      have hb0 : 0 ≤ bernPos (2 * Real.pi * σ / H) := (lt_trans zero_lt_one (one_lt_bernPos ha)).le
      rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hHpos, abs_of_nonneg hb0, one_div_mul_eq_div,
        div_le_iff₀ hHpos]
      linarith
    have hVal : ‖gvKM_pos σ H z‖ ≤ 9 := by
      rw [gvKM_pos_eq_formula hHpos (hsLine_ne0 γ)]
      calc ‖2 * (Real.pi : ℂ) / (H : ℂ) * (1 + I * z / (H : ℂ)) / E -
              I / (H : ℂ) * (bernPos (2 * Real.pi * σ / H) : ℂ)‖
          ≤ ‖2 * (Real.pi : ℂ) / (H : ℂ) * (1 + I * z / (H : ℂ)) / E‖ +
            ‖I / (H : ℂ) * (bernPos (2 * Real.pi * σ / H) : ℂ)‖ := norm_sub_le _ _
        _ = (2 * Real.pi / H) * ‖1 + I * z / (H : ℂ)‖ * (1 / ‖E‖) +
            ‖I / (H : ℂ) * (bernPos (2 * Real.pi * σ / H) : ℂ)‖ := by
            rw [norm_div, norm_mul, h2piH, div_eq_mul_inv, one_div]
        _ ≤ (2 * Real.pi / H) * (3 / 2) * (2 * H / Real.pi) + 1 / 2 := by
            have h1 := mul_le_mul_of_nonneg_left h1z (by positivity : 0 ≤ 2 * Real.pi / H)
            have h2 := mul_le_mul h1 hinvE (by positivity) (by positivity)
            linarith
        _ = 6 + 1 / 2 := by field_simp [Real.pi_ne_zero, hHpos.ne']; ring
        _ ≤ 9 := by norm_num
    have hNum : HasDerivAt (fun r : ℝ => (2 * (Real.pi : ℂ) / (H : ℂ)) * (1 + I * sLine r / (H : ℂ)))
        ((2 * (Real.pi : ℂ) / (H : ℂ)) * (I * I / (H : ℂ))) γ :=
      ((((hsLine_deriv γ).const_mul I).div_const (H : ℂ)).const_add 1).const_mul _
    have hDen : HasDerivAt (fun r : ℝ => 1 - Complex.exp (-2 * (Real.pi : ℂ) * sLine r / (H : ℂ)))
        (-(Complex.exp (-2 * (Real.pi : ℂ) * z / (H : ℂ)) * (-2 * (Real.pi : ℂ) * I / (H : ℂ)))) γ := by
      have harg : HasDerivAt (fun r : ℝ => -2 * (Real.pi : ℂ) * sLine r / (H : ℂ))
          (-2 * (Real.pi : ℂ) * I / (H : ℂ)) γ :=
        ((hsLine_deriv γ).const_mul (-2 * (Real.pi : ℂ))).div_const (H : ℂ)
      have hexp : HasDerivAt (fun r : ℝ => Complex.exp (-2 * (Real.pi : ℂ) * sLine r / (H : ℂ)))
          (Complex.exp (-2 * (Real.pi : ℂ) * z / (H : ℂ)) * (-2 * (Real.pi : ℂ) * I / (H : ℂ))) γ :=
        (Complex.hasDerivAt_exp _).comp γ harg
      have hsub : HasDerivAt (fun r : ℝ => 1 - Complex.exp (-2 * (Real.pi : ℂ) * sLine r / (H : ℂ)))
          (0 - Complex.exp (-2 * (Real.pi : ℂ) * z / (H : ℂ)) * (-2 * (Real.pi : ℂ) * I / (H : ℂ))) γ :=
        (hasDerivAt_const γ (1 : ℂ)).sub hexp
      simpa using hsub
    have hDeriv0 := (hNum.div hDen hE_ne).sub_const ((I / (H : ℂ)) * (bernPos (2 * Real.pi * σ / H) : ℂ))
    have hDeriv : HasDerivAt (fun r : ℝ => gvKM_pos σ H (sLine r))
        (((2 * (Real.pi : ℂ) / (H : ℂ) * (I * I / (H : ℂ))) * E -
          (2 * (Real.pi : ℂ) / (H : ℂ) * (1 + I * z / (H : ℂ))) *
            (-(Complex.exp (-2 * (Real.pi : ℂ) * z / (H : ℂ)) * (-2 * (Real.pi : ℂ) * I / (H : ℂ))))) /
          E ^ 2) γ :=
      hDeriv0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => gvKM_pos_eq_formula hHpos (hsLine_ne0 r))
    refine ⟨hVal, _, hDeriv, ?_⟩
    set num' : ℂ := (2 * (Real.pi : ℂ) / (H : ℂ)) * (I * I / (H : ℂ))
    set den' : ℂ := -(Complex.exp (-2 * (Real.pi : ℂ) * z / (H : ℂ)) * (-2 * (Real.pi : ℂ) * I / (H : ℂ)))
    have hnum'_norm : ‖num'‖ = 2 * Real.pi / H ^ 2 := by
      dsimp only [num']
      rw [norm_mul, h2piH, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hHpos]
      ring
    have hexp_le1 : ‖Complex.exp (-2 * (Real.pi : ℂ) * z / (H : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp]
      have hre : (-2 * (Real.pi : ℂ) * z / (H : ℂ)).re = -(Real.pi / H) := by
        have hrew : -2 * (Real.pi : ℂ) * z / (H : ℂ) =
            ((-(Real.pi / H) : ℝ) : ℂ) + (((-2 * Real.pi * γ / H : ℝ) : ℂ)) * I := by
          dsimp only [z, sLine]; push_cast
          have hHC : (H : ℂ) ≠ 0 := by exact_mod_cast hHpos.ne'
          field_simp [hHC]; ring
        rw [hrew]; simp
      rw [hre]; exact Real.exp_le_one_iff.mpr (by linarith [div_pos Real.pi_pos hHpos])
    have hden'_norm : ‖den'‖ ≤ 2 * Real.pi / H := by
      dsimp only [den']
      rw [norm_neg, norm_mul, norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, abs_of_pos hHpos, Complex.norm_I, mul_one]
      exact mul_le_of_le_one_left (by positivity) hexp_le1
    have hq_split : (num' * E - (2 * (Real.pi : ℂ) / (H : ℂ)) * (1 + I * z / (H : ℂ)) * den') / E ^ 2 =
        num' / E - ((2 * (Real.pi : ℂ) / (H : ℂ)) * (1 + I * z / (H : ℂ)) * den') / E ^ 2 := by
      field_simp [hE_ne]
    rw [hq_split]
    have ht1 : ‖num' / E‖ ≤ 1 := by
      rw [norm_div, hnum'_norm, div_eq_mul_inv]
      calc (2 * Real.pi / H ^ 2) * ‖E‖⁻¹
          ≤ (2 * Real.pi / H ^ 2) * (2 * H / Real.pi) :=
            mul_le_mul_of_nonneg_left (by simpa [one_div] using hinvE) (by positivity)
        _ = 4 / H := by field_simp [Real.pi_ne_zero, hHpos.ne']; ring
        _ ≤ 1 := by rw [div_le_one hHpos]; linarith
    have ht2 : ‖((2 * (Real.pi : ℂ) / (H : ℂ)) * (1 + I * z / (H : ℂ)) * den') / E ^ 2‖ ≤ 48 := by
      rw [norm_div, norm_mul, norm_mul, norm_pow, h2piH, div_eq_mul_inv, ← inv_pow]
      have hinv2 : (‖E‖⁻¹) ^ 2 ≤ (2 * H / Real.pi) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by simpa [one_div] using hinvE) 2
      have hnum_le : 2 * Real.pi / H * ‖1 + I * z / (H : ℂ)‖ * ‖den'‖ ≤
          2 * Real.pi / H * (3 / 2) * (2 * Real.pi / H) := by
        have h1 := mul_le_mul_of_nonneg_left h1z (by positivity : 0 ≤ 2 * Real.pi / H)
        exact mul_le_mul h1 hden'_norm (norm_nonneg _) (by positivity)
      calc (2 * Real.pi / H * ‖1 + I * z / (H : ℂ)‖ * ‖den'‖) * (‖E‖⁻¹) ^ 2
          ≤ (2 * Real.pi / H * (3 / 2) * (2 * Real.pi / H)) * (2 * H / Real.pi) ^ 2 :=
            mul_le_mul hnum_le hinv2 (by positivity) (by positivity)
        _ = 24 := by field_simp [Real.pi_ne_zero, hHpos.ne']; ring
        _ ≤ 48 := by norm_num
    exact (norm_sub_le _ _).trans (by linarith)
  have hMVT : ∀ (K : ℂ → ℂ) (hK_b : ∀ γ ∈ Set.Icc (0 : ℝ) H,
      ‖K (sLine γ)‖ ≤ 10 ∧ ∃ dK : ℂ, HasDerivAt (fun r => K (sLine r)) dK γ ∧ ‖dK‖ ≤ 70),
      ‖Complex.exp (((γ₁ * t : ℝ) : ℂ) * I) * K (sLine γ₁) -
        Complex.exp (((γ₂ * t : ℝ) : ℂ) * I) * K (sLine γ₂)‖ ≤ (10 * t + 70) * |γ₁ - γ₂| := by
    intro K hK_b
    let f : ℝ → ℂ := fun r => Complex.exp (((r * t : ℝ) : ℂ) * I) * K (sLine r)
    have hderiv : ∀ r ∈ Set.Icc (0 : ℝ) H, ∃ df : ℂ, HasDerivAt f df r ∧ ‖df‖ ≤ 10 * t + 70 := by
      intro r hr
      obtain ⟨hKv, dK, hdK, hdK_le⟩ := hK_b r hr
      have hof : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) r := Complex.ofRealCLM.hasDerivAt
      have harg : HasDerivAt (fun u : ℝ => ((u * t : ℝ) : ℂ) * I) ((t : ℂ) * I) r := by
        have h : HasDerivAt (fun u : ℝ => (u : ℂ) * ((t : ℂ) * I)) (1 * ((t : ℂ) * I)) r :=
          hof.mul_const ((t : ℂ) * I)
        have hfun : (fun u : ℝ => (u : ℂ) * ((t : ℂ) * I)) = fun u => ((u * t : ℝ) : ℂ) * I := by
          ext u; push_cast; ring
        rw [hfun, one_mul] at h; exact h
      have hexp : HasDerivAt (fun u : ℝ => Complex.exp (((u * t : ℝ) : ℂ) * I))
          (Complex.exp (((r * t : ℝ) : ℂ) * I) * ((t : ℂ) * I)) r :=
        (Complex.hasDerivAt_exp _).comp r harg
      refine ⟨_, hexp.mul hdK, ?_⟩
      have hexp1 : ‖Complex.exp (((r * t : ℝ) : ℂ) * I)‖ = 1 := by
        rw [Complex.norm_exp]; simp
      calc ‖Complex.exp (((r * t : ℝ) : ℂ) * I) * ((t : ℂ) * I) * K (sLine r) +
              Complex.exp (((r * t : ℝ) : ℂ) * I) * dK‖
          ≤ ‖Complex.exp (((r * t : ℝ) : ℂ) * I) * ((t : ℂ) * I) * K (sLine r)‖ +
            ‖Complex.exp (((r * t : ℝ) : ℂ) * I) * dK‖ := norm_add_le _ _
        _ = t * ‖K (sLine r)‖ + ‖dK‖ := by
            rw [norm_mul, norm_mul, norm_mul, hexp1, one_mul, norm_mul, hexp1, one_mul,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht_nn, Complex.norm_I, mul_one]
        _ ≤ 10 * t + 70 := by nlinarith
    have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := deriv f) (s := Set.Icc (0 : ℝ) H) (C := 10 * t + 70)
      (fun r hr => (Classical.choose_spec (hderiv r hr)).1.hasDerivWithinAt.congr_deriv
        ((Classical.choose_spec (hderiv r hr)).1.deriv.symm))
      (fun r hr => by
        rw [(Classical.choose_spec (hderiv r hr)).1.deriv]
        exact (Classical.choose_spec (hderiv r hr)).2)
      (convex_Icc 0 H) ⟨h2, h2H⟩ ⟨h1, h1H⟩
    simpa [f, Real.norm_eq_abs] using hnorm
  constructor
  · refine hMVT (gvKM_pos σ H) fun γ hγ => ?_
    obtain ⟨hv, dK, hd, hdl⟩ := hKM_bounds γ hγ
    exact ⟨by linarith, dK, hd, by linarith⟩
  · refine hMVT (gvKm_pos σ H) fun γ hγ => ?_
    obtain ⟨hv, dK, hd, hdl⟩ := hKM_bounds γ hγ
    have hEq : (fun r : ℝ => gvKm_pos σ H (sLine r)) = fun r =>
        gvKM_pos σ H (sLine r) - 2 * (Real.pi : ℂ) / (H : ℂ) -
          2 * (Real.pi : ℂ) * I / (H : ℂ) ^ 2 * (sLine r - (σ : ℂ)) := by
      ext r; unfold gvKm_pos gvKM_pos gvAm gvBm; ring
    have h2piH : ‖2 * (Real.pi : ℂ) / (H : ℂ)‖ ≤ 1 / 2 := by
      rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hHpos, div_le_iff₀ hHpos]
      nlinarith [Real.pi_lt_d4]
    have hlin_v : ‖2 * (Real.pi : ℂ) * I / (H : ℂ) ^ 2 * (sLine γ - (σ : ℂ))‖ ≤ 1 / 2 := by
      have hsn : ‖sLine γ - (σ : ℂ)‖ ≤ 2 + H := by
        calc ‖sLine γ - (σ : ℂ)‖ ≤ |(sLine γ - (σ : ℂ)).re| + |(sLine γ - (σ : ℂ)).im| :=
              Complex.norm_le_abs_re_add_abs_im _
          _ = |1 / 2 - σ| + |γ| := by simp [sLine]
          _ ≤ 2 + H := add_le_add (abs_le.mpr ⟨by linarith, by linarith⟩) (by rw [abs_of_nonneg hγ.1]; exact hγ.2)
      rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hHpos, div_mul_eq_mul_div,
        div_le_iff₀ (sq_pos_of_pos hHpos)]
      nlinarith [Real.pi_lt_d4, Real.pi_pos, hsn, hH]
    have hVal_m : ‖gvKm_pos σ H (sLine γ)‖ ≤ 10 := by
      rw [congrFun hEq γ]
      have t1 := norm_sub_le (gvKM_pos σ H (sLine γ) - 2 * (Real.pi : ℂ) / (H : ℂ))
        (2 * (Real.pi : ℂ) * I / (H : ℂ) ^ 2 * (sLine γ - (σ : ℂ)))
      have t2 := norm_sub_le (gvKM_pos σ H (sLine γ)) (2 * (Real.pi : ℂ) / (H : ℂ))
      linarith
    have hd_lin : HasDerivAt (fun r : ℝ => 2 * (Real.pi : ℂ) * I / (H : ℂ) ^ 2 * (sLine r - (σ : ℂ)))
        (2 * (Real.pi : ℂ) * I / (H : ℂ) ^ 2 * I) γ :=
      ((hsLine_deriv γ).sub_const (σ : ℂ)).const_mul _
    have hd_m : HasDerivAt (fun r : ℝ => gvKm_pos σ H (sLine r))
        (dK - 2 * (Real.pi : ℂ) * I / (H : ℂ) ^ 2 * I) γ := by
      rw [hEq]; exact (hd.sub_const _).sub hd_lin
    have hdl_lin : ‖2 * (Real.pi : ℂ) * I / (H : ℂ) ^ 2 * I‖ ≤ 1 := by
      rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, mul_one, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hHpos, div_le_one (sq_pos_of_pos hHpos)]
      nlinarith [Real.pi_lt_d4, hH]
    exact ⟨hVal_m, _, hd_m, (norm_sub_le _ _).trans (by linarith)⟩

/-- **`1/γ`-Weighted Exact Box-Sum Substitution Theorem**:
    replaces `gvMidErrConst boxes Tmax` with the `~10¹⁰×` smaller `gvMidErrConstWeighted H boxes Tmax`! -/
theorem gv_finite_sum_sub_boxes_weighted_le {σ x Tmax : ℝ}
    (hσ1 : 0 < σ) (hσ2 : σ ≤ 2) (hx : 1 ≤ x) (ht : Real.log x ≤ Tmax)
    {H : ℕ} (hH : 200 ≤ (H : ℝ))
    {boxes : List Buthe.ZeroBox} (hval : ValidWideZeroList 0 H boxes) :
    |(∑ i ∈ zerosUpTo (H : ℝ), gvZeroTermM σ (H : ℝ) x (riemannXiZeros i)).re -
      Real.sqrt x * gvBoxSumM σ (H : ℝ) x boxes| ≤
      Real.sqrt x * gvMidErrConstWeighted (H : ℝ) boxes Tmax ∧
    |(∑ i ∈ zerosUpTo (H : ℝ), gvZeroTermm σ (H : ℝ) x (riemannXiZeros i)).re -
      Real.sqrt x * gvBoxSumm σ (H : ℝ) x boxes| ≤
      Real.sqrt x * gvMidErrConstWeighted (H : ℝ) boxes Tmax := by
  classical
  have hxPos : 0 < x := by linarith
  have hHpos : (0 : ℝ) < (H : ℝ) := by linarith
  obtain ⟨hcrit, hpair, hbox, hcov⟩ := hval
  have hnodup : boxes.Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    exact hpair.imp_of_mem fun {a b} ha _ hlt heq => by
      subst heq; have := (hbox a ha).1; linarith
  set I_pos := (zerosUpTo (H : ℝ)).filter (fun i => 0 < (riemannXiZeros i).im)
  set I_neg := (zerosUpTo (H : ℝ)).filter (fun i => (riemannXiZeros i).im < 0)
  have hdisj : Disjoint I_pos I_neg := Finset.disjoint_left.mpr fun i h1 h2 => by
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hun : zerosUpTo (H : ℝ) = I_pos ∪ I_neg := by
    ext i; simp only [I_pos, I_neg, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hi
      rcases lt_or_gt_of_ne (riemannXiZeros_im_ne_zero i) with hlt | hgt
      · exact Or.inr ⟨hi, hlt⟩
      · exact Or.inl ⟨hi, hgt⟩
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
  obtain ⟨e, he⟩ := exists_equiv_riemannXiZeros_conj
  have hI_neg_eq : I_neg = I_pos.image e := by
    ext j; simp only [I_pos, I_neg, Finset.mem_image, Finset.mem_filter, mem_zerosUpTo]
    constructor
    · rintro ⟨hab, hneg⟩
      refine ⟨e.symm j, ⟨?_, ?_⟩, e.apply_symm_apply j⟩
      · have heq := he (e.symm j); rw [e.apply_symm_apply] at heq
        have him : (riemannXiZeros (e.symm j)).im = -(riemannXiZeros j).im := by
          have := congrArg Complex.im heq; simp at this; linarith
        rw [him, abs_neg]; exact hab
      · have heq := he (e.symm j); rw [e.apply_symm_apply] at heq
        have him : (riemannXiZeros (e.symm j)).im = -(riemannXiZeros j).im := by
          have := congrArg Complex.im heq; simp at this; linarith
        linarith
    · rintro ⟨i, ⟨hab, hpos⟩, rfl⟩
      rw [he i, Complex.conj_im, abs_neg]; exact ⟨hab, by linarith⟩
  set Z_pos : Finset ℂ := I_pos.image riemannXiZeros
  have hmem_Ipos : ∀ i, i ∈ I_pos ↔ 0 < (riemannXiZeros i).im ∧ (riemannXiZeros i).im ≤ (H : ℝ) := fun i => by
    simp only [I_pos, Finset.mem_filter, mem_zerosUpTo]
    exact ⟨fun ⟨hab, hpos⟩ => ⟨hpos, by rwa [abs_of_pos hpos] at hab⟩,
      fun ⟨hpos, hle⟩ => ⟨by rwa [abs_of_pos hpos], hpos⟩⟩
  have hmem_Zpos : ∀ z : ℂ, z ∈ Z_pos ↔ Buthe.IsZeroInBand 0 H z := fun z => by
    simp only [Z_pos, Finset.mem_image, hmem_Ipos, Buthe.IsZeroInBand, Nat.cast_zero]
    constructor
    · rintro ⟨i, ⟨h0, hH⟩, rfl⟩
      exact ⟨riemannXiZeros_re_pos i, riemannXiZeros_re_lt_one i, h0, hH, riemannXiZeros_zeta_eq_zero i⟩
    · rintro ⟨hre0, hre1, h0, hH, hζ0⟩
      have hξ0 : riemannXi z = 0 := (riemannXi_eq_zero_iff hre0 hre1).mpr hζ0
      obtain ⟨hord, hsupp⟩ := riemannXi_mem_support_of_zero_w hξ0
      exact ⟨⟨⟨z, hsupp⟩, ⟨0, hord⟩⟩, ⟨h0, hH⟩, rfl⟩
  let zOfBox : (b : Buthe.ZeroBox) → b ∈ boxes.toFinset → ℂ :=
    fun b hb => Classical.choose (hbox b (List.mem_toFinset.mp hb)).2.2.1
  have hzOfBox_spec : ∀ b (hb : b ∈ boxes.toFinset),
      Buthe.IsZeroInBand 0 H (zOfBox b hb) ∧ b.contains (zOfBox b hb) :=
    fun b hb => (Classical.choose_spec (hbox b (List.mem_toFinset.mp hb)).2.2.1).1
  have hzOfBox_mult : ∀ b (hb : b ∈ boxes.toFinset),
      (MeromorphicOn.divisor riemannXi ⊤ (zOfBox b hb)).toNat = b.multiplicity := fun b hb => by
    have ⟨hband, hcont⟩ := hzOfBox_spec b hb
    have hordζ : analyticOrderAt riemannZeta (zOfBox b hb) = b.multiplicity :=
      (hbox b (List.mem_toFinset.mp hb)).2.2.2 _ hband hcont
    have hOpen : DifferentiableOn ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
      fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
    have hAnζ : AnalyticAt ℂ riemannZeta (zOfBox b hb) :=
      hOpen.analyticAt (isOpen_compl_singleton.mem_nhds (fun h1 => by
        have hre1 : (zOfBox b hb).re = 1 := by rw [Set.mem_singleton_iff.mp h1]; simp
        linarith [hband.2.1]))
    have hmer : meromorphicOrderAt riemannXi (zOfBox b hb) = (b.multiplicity : ℤ) := by
      rw [meromorphicOrderAt_riemannXi_eq_riemannZeta hband.1 hband.2.1, hAnζ.meromorphicOrderAt_eq, hordζ]
      simp
    rw [Set.top_eq_univ, MeromorphicOn.divisor_apply analyticOnNhd_riemannXi.meromorphicOn (Set.mem_univ _), hmer]
    simp
  have hCommon : ∀ (T : ℂ → ℂ) (K : ℂ → ℂ)
      (hT_conj : ∀ ρ : ℂ, ρ ≠ 0 → ρ.im ≠ 0 → T (starRingEnd ℂ ρ) = starRingEnd ℂ (T ρ))
      (hT_pos : ∀ γ : ℝ, 0 < γ →
        (T ((1 / 2 : ℂ) + (γ : ℂ) * I)).re =
          Real.sqrt x * (Complex.exp (((γ * Real.log x : ℝ) : ℂ) * I) * K ((1 / 2 : ℂ) + (γ : ℂ) * I)).re)
      (hLipUnif : ∀ γ₁ γ₂ : ℝ, 0 ≤ γ₁ → γ₁ ≤ (H : ℝ) → 0 ≤ γ₂ → γ₂ ≤ (H : ℝ) →
        ‖Complex.exp (((γ₁ * Real.log x : ℝ) : ℂ) * I) * K ((1 / 2 : ℂ) + (γ₁ : ℂ) * I) -
         Complex.exp (((γ₂ * Real.log x : ℝ) : ℂ) * I) * K ((1 / 2 : ℂ) + (γ₂ : ℂ) * I)‖ ≤
          (10 * Real.log x + 70) * |γ₁ - γ₂|)
      (hLipW : ∀ γ_lo γ₁ γ₂ : ℝ, 1 ≤ γ_lo → γ_lo ≤ γ₁ → γ₁ ≤ (H : ℝ) → γ_lo ≤ γ₂ → γ₂ ≤ (H : ℝ) →
        ‖Complex.exp (((γ₁ * Real.log x : ℝ) : ℂ) * I) * K ((1 / 2 : ℂ) + (γ₁ : ℂ) * I) -
         Complex.exp (((γ₂ * Real.log x : ℝ) : ℂ) * I) * K ((1 / 2 : ℂ) + (γ₂ : ℂ) * I)‖ ≤
          (Real.log x * (2 / γ_lo + 2 / (H : ℝ)) + (4 / γ_lo ^ 2 + 200 / (H : ℝ) ^ 2)) * |γ₁ - γ₂|),
      |(∑ i ∈ zerosUpTo (H : ℝ), T (riemannXiZeros i)).re -
        Real.sqrt x * (2 * (boxes.map fun b => (b.multiplicity : ℝ) *
          (Complex.exp (((boxClampedMid (H : ℝ) b * Real.log x : ℝ) : ℂ) * I) *
            K ((1 / 2 : ℂ) + (boxClampedMid (H : ℝ) b : ℂ) * I)).re).sum)| ≤
        Real.sqrt x * gvMidErrConstWeighted (H : ℝ) boxes Tmax := by
    intro T K hT_conj hT_pos hLipUnif hLipW
    have hRe_eq : (∑ i ∈ zerosUpTo (H : ℝ), T (riemannXiZeros i)).re =
        2 * ∑ i ∈ I_pos, (T (riemannXiZeros i)).re := by
      rw [hun, Finset.sum_union hdisj, Complex.add_re, hI_neg_eq,
        Finset.sum_image (fun _ _ _ _ h => e.injective h), Complex.re_sum, Complex.re_sum]
      have hconj : ∑ i ∈ I_pos, (T (riemannXiZeros (e i))).re = ∑ i ∈ I_pos, (T (riemannXiZeros i)).re :=
        Finset.sum_congr rfl fun i _ => by
          rw [he i, hT_conj _ (riemannXiZeros_ne_zero i) (riemannXiZeros_im_ne_zero i), Complex.conj_re]
      rw [hconj]; ring
    have hFiber : ∑ i ∈ I_pos, (T (riemannXiZeros i)).re =
        ∑ z ∈ Z_pos, ((MeromorphicOn.divisor riemannXi ⊤ z).toNat : ℝ) * (T z).re := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := riemannXiZeros) (t := Z_pos)
        (fun i hi => Finset.mem_image_of_mem _ hi)]
      refine Finset.sum_congr rfl fun z hz => ?_
      have hcongr : ∑ i ∈ I_pos.filter (fun i => riemannXiZeros i = z), (T (riemannXiZeros i)).re =
          ((I_pos.filter (fun i => riemannXiZeros i = z)).card : ℝ) * (T z).re := by
        rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2], Finset.sum_const, nsmul_eq_mul]
      rw [hcongr]; congr 1
      have hcard_z : (I_pos.filter (fun i => riemannXiZeros i = z)).card =
          (MeromorphicOn.divisor riemannXi ⊤ z).toNat := by
        rw [← ncard_setOf_riemannXiZeros_eq z, Set.ncard_eq_toFinset_card _ (finite_setOf_riemannXiZeros_eq z)]
        congr 1; ext i
        simp only [Finset.mem_filter, hmem_Ipos, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨fun h => h.2, fun heq => ⟨by rw [heq]; exact ⟨by simpa using ((hmem_Zpos z).mp hz).2.2.1,
          ((hmem_Zpos z).mp hz).2.2.2.1⟩, heq⟩⟩
      exact_mod_cast hcard_z
    have hBij : ∑ z ∈ Z_pos, ((MeromorphicOn.divisor riemannXi ⊤ z).toNat : ℝ) * (T z).re =
        ∑ b ∈ boxes.toFinset.attach, (b.1.multiplicity : ℝ) * (T (zOfBox b.1 b.2)).re := by
      symm
      refine Finset.sum_bij (fun b _ => zOfBox b.1 b.2) (fun b _ => (hmem_Zpos _).mpr (hzOfBox_spec b.1 b.2).1)
        ?_ ?_ (fun b _ => by rw [hzOfBox_mult b.1 b.2])
      · intro b₁ _ b₂ _ heq
        apply Subtype.ext; by_contra hne
        have hc1 := (hzOfBox_spec b₁.1 b₁.2).2
        have hc2 : b₂.1.contains (zOfBox b₁.1 b₁.2) := heq ▸ (hzOfBox_spec b₂.1 b₂.2).2
        have hpair_or : ∀ {L : List Buthe.ZeroBox}, L.Pairwise (fun a b => a.upper < b.lower) →
            ∀ {a b : Buthe.ZeroBox}, a ∈ L → b ∈ L → a ≠ b →
            a.upper < b.lower ∨ b.upper < a.lower := by
          intro L hL a b ha hb hab
          induction L with
          | nil => exact absurd ha List.not_mem_nil
          | cons hd tl ih =>
            rw [List.pairwise_cons] at hL
            rcases List.mem_cons.mp ha with rfl | hat
            · rcases List.mem_cons.mp hb with rfl | hbt
              · exact absurd rfl hab
              · exact Or.inl (hL.1 b hbt)
            · rcases List.mem_cons.mp hb with rfl | hbt
              · exact Or.inr (hL.1 a hat)
              · exact ih hL.2 hat hbt
        rcases hpair_or hpair (List.mem_toFinset.mp b₁.2) (List.mem_toFinset.mp b₂.2) hne with h12 | h21
        · have : (b₁.1.upper : ℝ) < (b₂.1.lower : ℝ) := by exact_mod_cast h12
          linarith [hc1.2, hc2.1]
        · have : (b₂.1.upper : ℝ) < (b₁.1.lower : ℝ) := by exact_mod_cast h21
          linarith [hc2.2, hc1.1]
      · intro z hz
        have hband := (hmem_Zpos z).mp hz
        obtain ⟨b, hb_mem, hb_cont⟩ := hcov z hband
        refine ⟨⟨b, List.mem_toFinset.mpr hb_mem⟩, Finset.mem_attach _ _, ?_⟩
        exact ((Classical.choose_spec (hbox b hb_mem).2.2.1).2 z ⟨hband, hb_cont⟩).symm
    have hBox_eq : Real.sqrt x * (2 * (boxes.map fun b => (b.multiplicity : ℝ) *
          (Complex.exp (((boxClampedMid (H : ℝ) b * Real.log x : ℝ) : ℂ) * I) *
            K ((1 / 2 : ℂ) + (boxClampedMid (H : ℝ) b : ℂ) * I)).re).sum) =
        2 * ∑ b ∈ boxes.toFinset.attach, (b.1.multiplicity : ℝ) *
          (Real.sqrt x * (Complex.exp (((boxClampedMid (H : ℝ) b.1 * Real.log x : ℝ) : ℂ) * I) *
            K ((1 / 2 : ℂ) + (boxClampedMid (H : ℝ) b.1 : ℂ) * I)).re) := by
      have h1 := (List.sum_toFinset (f := fun b : Buthe.ZeroBox => (b.multiplicity : ℝ) *
        (Complex.exp (((boxClampedMid (H : ℝ) b * Real.log x : ℝ) : ℂ) * I) *
          K ((1 / 2 : ℂ) + (boxClampedMid (H : ℝ) b : ℂ) * I)).re) hnodup).symm
      rw [h1, ← Finset.sum_attach (s := boxes.toFinset), ← mul_assoc, mul_comm (Real.sqrt x) 2,
        mul_assoc, Finset.mul_sum]
      exact congrArg (2 * ·) (Finset.sum_congr rfl fun b _ => by ring)
    rw [hRe_eq, hFiber, hBij, hBox_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      ← Finset.sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)).trans ?_
    have hterm : ∀ b ∈ boxes.toFinset.attach,
        |(b.1.multiplicity : ℝ) * (T (zOfBox b.1 b.2)).re -
          (b.1.multiplicity : ℝ) * (Real.sqrt x *
            (Complex.exp (((boxClampedMid (H : ℝ) b.1 * Real.log x : ℝ) : ℂ) * I) *
              K ((1 / 2 : ℂ) + (boxClampedMid (H : ℝ) b.1 : ℂ) * I)).re)| ≤
        Real.sqrt x * ((b.1.multiplicity : ℝ) * boxHalfWidth b.1 * gvBoxLipWeight (H : ℝ) Tmax b.1) := fun b _ => by
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have ⟨hband, hcont⟩ := hzOfBox_spec b.1 b.2
      have hre : (zOfBox b.1 b.2).re = 1 / 2 := hcrit _ hband
      have hz_eq : zOfBox b.1 b.2 = (1 / 2 : ℂ) + ((zOfBox b.1 b.2).im : ℂ) * I := by
        apply Complex.ext <;> simp [hre]
      have hz_pos : 0 < (zOfBox b.1 b.2).im := by simpa using hband.2.2.1
      have hz_leH : (zOfBox b.1 b.2).im ≤ (H : ℝ) := hband.2.2.2.1
      have hle_lu : (b.1.lower : ℝ) ≤ (b.1.upper : ℝ) := by
        exact_mod_cast (hbox b.1 (List.mem_toFinset.mp b.2)).1
      have hmid_eq : boxMid b.1 = ((b.1.lower : ℝ) + (b.1.upper : ℝ)) / 2 := by
        unfold boxMid; push_cast; ring
      have hmid_ge0 : 0 ≤ boxClampedMid (H : ℝ) b.1 := le_max_left _ _
      have hmid_leH : boxClampedMid (H : ℝ) b.1 ≤ (H : ℝ) := max_le hHpos.le (min_le_left _ _)
      have hdist_raw : |(zOfBox b.1 b.2).im - boxMid b.1| ≤ boxHalfWidth b.1 := by
        unfold boxHalfWidth; rw [hmid_eq, abs_le]; constructor <;> linarith [hcont.1, hcont.2]
      have hdist : |(zOfBox b.1 b.2).im - boxClampedMid (H : ℝ) b.1| ≤ boxHalfWidth b.1 := by
        refine le_trans ?_ hdist_raw
        unfold boxClampedMid
        rw [abs_le]
        constructor
        · rcases le_total (boxMid b.1) (H : ℝ) with h1 | h1
          · rw [min_eq_right h1]
            rcases le_total 0 (boxMid b.1) with h2 | h2
            · rw [max_eq_right h2]; linarith [neg_abs_le ((zOfBox b.1 b.2).im - boxMid b.1)]
            · rw [max_eq_left h2]; linarith [abs_nonneg ((zOfBox b.1 b.2).im - boxMid b.1)]
          · rw [min_eq_left h1, max_eq_right hHpos.le]
            linarith [neg_abs_le ((zOfBox b.1 b.2).im - boxMid b.1)]
        · rcases le_total (boxMid b.1) (H : ℝ) with h1 | h1
          · rw [min_eq_right h1]
            linarith [le_max_right (0 : ℝ) (boxMid b.1), le_abs_self ((zOfBox b.1 b.2).im - boxMid b.1)]
          · rw [min_eq_left h1, max_eq_right hHpos.le]
            linarith [abs_nonneg ((zOfBox b.1 b.2).im - boxMid b.1)]
      rw [hz_eq, hT_pos _ hz_pos, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg x), ← Complex.sub_re]
      have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
      have hL : |((Complex.exp (((((zOfBox b.1 b.2).im * Real.log x : ℝ) : ℂ) * I)) *
            K ((1 / 2 : ℂ) + ((zOfBox b.1 b.2).im : ℂ) * I)) -
            (Complex.exp (((boxClampedMid (H : ℝ) b.1 * Real.log x : ℝ) : ℂ) * I) *
              K ((1 / 2 : ℂ) + (boxClampedMid (H : ℝ) b.1 : ℂ) * I))).re| ≤
          gvBoxLipWeight (H : ℝ) Tmax b.1 * boxHalfWidth b.1 := by
        unfold gvBoxLipWeight
        split_ifs with hlo1
        · have hlo_le_z : (b.1.lower : ℝ) ≤ (zOfBox b.1 b.2).im := hcont.1
          have hlo_le_H : (b.1.lower : ℝ) ≤ (H : ℝ) := hlo_le_z.trans hz_leH
          have hlo_le_mid : (b.1.lower : ℝ) ≤ boxClampedMid (H : ℝ) b.1 := by
            unfold boxClampedMid
            refine le_trans ?_ (le_max_right _ _)
            exact le_min hlo_le_H (by rw [hmid_eq]; linarith)
          have h1 := (Complex.abs_re_le_norm _).trans
            (hLipW (b.1.lower : ℝ) (zOfBox b.1 b.2).im (boxClampedMid (H : ℝ) b.1)
              hlo1 hlo_le_z hz_leH hlo_le_mid hmid_leH)
          have hcoeff_pos : 0 ≤ 2 / (b.1.lower : ℝ) + 2 / (H : ℝ) := by positivity
          have hL_le : Real.log x * (2 / (b.1.lower : ℝ) + 2 / (H : ℝ)) +
                (4 / (b.1.lower : ℝ) ^ 2 + 200 / (H : ℝ) ^ 2) ≤
              Tmax * (2 / (b.1.lower : ℝ) + 2 / (H : ℝ)) +
                (4 / (b.1.lower : ℝ) ^ 2 + 200 / (H : ℝ) ^ 2) := by
            have := mul_le_mul_of_nonneg_right ht hcoeff_pos; linarith
          have hL_nn : 0 ≤ Tmax * (2 / (b.1.lower : ℝ) + 2 / (H : ℝ)) +
              (4 / (b.1.lower : ℝ) ^ 2 + 200 / (H : ℝ) ^ 2) := by
            have : 0 ≤ Tmax := hlog0.trans ht; positivity
          exact h1.trans (mul_le_mul hL_le hdist (abs_nonneg _) hL_nn)
        · have h1 := (Complex.abs_re_le_norm _).trans
            (hLipUnif _ _ hz_pos.le hz_leH hmid_ge0 hmid_leH)
          exact h1.trans (mul_le_mul (by linarith) hdist (abs_nonneg _) (by linarith))
      calc (b.1.multiplicity : ℝ) * (Real.sqrt x *
            |((Complex.exp (((((zOfBox b.1 b.2).im * Real.log x : ℝ) : ℂ) * I)) *
              K ((1 / 2 : ℂ) + ((zOfBox b.1 b.2).im : ℂ) * I)) -
              (Complex.exp (((boxClampedMid (H : ℝ) b.1 * Real.log x : ℝ) : ℂ) * I) *
                K ((1 / 2 : ℂ) + (boxClampedMid (H : ℝ) b.1 : ℂ) * I))).re|)
          ≤ (b.1.multiplicity : ℝ) * (Real.sqrt x * (gvBoxLipWeight (H : ℝ) Tmax b.1 * boxHalfWidth b.1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL (Real.sqrt_nonneg x)) (Nat.cast_nonneg _)
        _ = Real.sqrt x * ((b.1.multiplicity : ℝ) * boxHalfWidth b.1 * gvBoxLipWeight (H : ℝ) Tmax b.1) := by
            ring
    have hMapSum : (boxes.map fun b =>
          (b.multiplicity : ℝ) * boxHalfWidth b * gvBoxLipWeight (H : ℝ) Tmax b).sum =
        ∑ b ∈ boxes.toFinset.attach,
          (b.1.multiplicity : ℝ) * boxHalfWidth b.1 * gvBoxLipWeight (H : ℝ) Tmax b.1 := by
      rw [← List.sum_toFinset _ hnodup, ← Finset.sum_attach]
    calc 2 * ∑ b ∈ boxes.toFinset.attach,
          |(b.1.multiplicity : ℝ) * (T (zOfBox b.1 b.2)).re -
            (b.1.multiplicity : ℝ) * (Real.sqrt x *
              (Complex.exp (((boxClampedMid (H : ℝ) b.1 * Real.log x : ℝ) : ℂ) * I) *
                K ((1 / 2 : ℂ) + (boxClampedMid (H : ℝ) b.1 : ℂ) * I)).re)|
        ≤ 2 * ∑ b ∈ boxes.toFinset.attach,
            Real.sqrt x * ((b.1.multiplicity : ℝ) * boxHalfWidth b.1 * gvBoxLipWeight (H : ℝ) Tmax b.1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by norm_num)
      _ = Real.sqrt x * gvMidErrConstWeighted (H : ℝ) boxes Tmax := by
          rw [← Finset.mul_sum, ← hMapSum]; unfold gvMidErrConstWeighted; ring
  have hexp_half : ∀ γ : ℝ, Complex.exp (((1 / 2 : ℂ) + (γ : ℂ) * I) * (Real.log x : ℂ)) =
      (Real.sqrt x : ℂ) * Complex.exp (((γ * Real.log x : ℝ) : ℂ) * I) := fun γ => by
    have hsq : Complex.exp (((1 / 2 : ℂ) * (Real.log x : ℂ))) = (Real.sqrt x : ℂ) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hxPos, Complex.ofReal_exp]
      congr 1; push_cast; ring
    rw [← hsq, ← Complex.exp_add]; congr 1; push_cast; ring
  constructor
  · exact hCommon (gvZeroTermM σ (H : ℝ) x) (gvKM_pos σ (H : ℝ))
      (fun ρ h0 hi => gvZeroTermM_conj_w hHpos h0 hi)
      (fun γ hγ => by
        unfold gvZeroTermM; simp only [Complex.add_im, Complex.div_ofNat_im, Complex.one_im,
          zero_div, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
          Complex.I_re, mul_zero, add_zero, zero_add, hγ, ↓reduceIte, hexp_half, mul_assoc]
        simp [Complex.mul_re])
      (fun γ₁ γ₂ h1 h1H h2 h2H => (norm_gvTerm_sub_le_unif hσ1 hσ2 hH hx h1 h1H h2 h2H).1)
      (fun γ_lo γ₁ γ₂ hlo1 h1lo h1H h2lo h2H =>
        (norm_gvTerm_sub_le_weighted hσ1 hσ2 hH hx hlo1 h1lo h1H h2lo h2H).1)
  · exact hCommon (gvZeroTermm σ (H : ℝ) x) (gvKm_pos σ (H : ℝ))
      (fun ρ h0 hi => gvZeroTermm_conj_w hHpos h0 hi)
      (fun γ hγ => by
        unfold gvZeroTermm; simp only [Complex.add_im, Complex.div_ofNat_im, Complex.one_im,
          zero_div, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
          Complex.I_re, mul_zero, add_zero, zero_add, hγ, ↓reduceIte, hexp_half, mul_assoc]
        simp [Complex.mul_re])
      (fun γ₁ γ₂ h1 h1H h2 h2H => (norm_gvTerm_sub_le_unif hσ1 hσ2 hH hx h1 h1H h2 h2H).2)
      (fun γ_lo γ₁ γ₂ hlo1 h1lo h1H h2lo h2H =>
        (norm_gvTerm_sub_le_weighted hσ1 hσ2 hH hx hlo1 h1lo h1H h2lo h2H).2)

/-! ### 5. Master `1/γ`-Weighted Zero-Tail Stage-3 Theorems & Ready-to-Use `10¹⁹` Certificates -/

/-- **Master `1/γ`-Weighted Zero-Tail Stage-3 Theorem (under OpenAI Family 384 / Full RH)**:
    replaces the unweighted midpoint error with `gvMidErrConstWeighted (H : ℝ) boxes Tmax` (`~10¹⁰×` tighter!). -/
theorem psiBoundOn_of_validWideZeroList_bandlimited_weighted_OAI_RH
    {H : ℕ} (hH : 200 ≤ (H : ℝ))
    {boxes : List Buthe.ZeroBox} (hval : ValidWideZeroList 0 H boxes)
    {lo hi : ℕ} (hlo : 3 ≤ lo)
    (hBound : ∀ x : ℝ, (lo : ℝ) < x → x ≤ (hi : ℝ) →
      let σ := 1 + 1 / Real.log x
      let Tmax := Real.log (hi : ℝ)
      let err := gvMidErrConstWeighted (H : ℝ) boxes Tmax + gvErrConst σ (H : ℝ) x / Real.sqrt x
      Real.sqrt x * (bernPos (2 * Real.pi / (H : ℝ)) - 1) -
          gvBoxSumM σ (H : ℝ) x boxes + err ≤ 47 / 50 ∧
      Real.sqrt x * (1 - bernNeg (2 * Real.pi / (H : ℝ))) +
          gvBoxSumm σ (H : ℝ) x boxes + err ≤ 47 / 50) :
    Buthe.PsiBoundOn lo hi := by
  intro x hlo_x hx_hi
  have hlo3 : (3 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo
  have hx3 : (3 : ℝ) ≤ x := by linarith
  have hxPos : 0 < x := by linarith
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxPos
  have hsq_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxPos.le
  have hHpos : (0 : ℝ) < (H : ℝ) := by linarith
  have hlog_gt1 : 1 < Real.log x := by
    rw [← Real.exp_lt_exp, Real.exp_log hxPos]
    linarith [Real.exp_one_lt_d9]
  set σ : ℝ := 1 + 1 / Real.log x
  have hσ1 : 1 < σ := by dsimp only [σ]; linarith [one_div_pos.mpr (by linarith : 0 < Real.log x)]
  have hσ2 : σ ≤ 2 := by
    dsimp only [σ]
    have : 1 / Real.log x ≤ 1 := (div_le_one (by linarith)).mpr hlog_gt1.le
    linarith
  have ht_le : Real.log x ≤ Real.log (hi : ℝ) := Real.log_le_log hxPos hx_hi
  obtain ⟨hSandLo, hSandHi⟩ := psi_gv_sandwich hσ1 hHpos (x := x) (by linarith)
  have hEF_M := explicit_formula_gvM_OAI_RH hσ1 hσ2 hH hx3
  have hEF_m := explicit_formula_gvm_OAI_RH hσ1 hσ2 hH hx3
  obtain ⟨hMid_M, hMid_m⟩ :=
    gv_finite_sum_sub_boxes_weighted_le (by linarith) hσ2 (by linarith) ht_le hH hval
  obtain ⟨hUp, hDn⟩ := hBound x hlo_x hx_hi
  have hRe_M : |psiGVM σ (H : ℝ) x - x * bernPos (2 * Real.pi / (H : ℝ)) +
        (∑ i ∈ zerosUpTo (H : ℝ), gvZeroTermM σ (H : ℝ) x (riemannXiZeros i)).re| ≤
      gvErrConst σ (H : ℝ) x := by
    refine le_trans ?_ hEF_M
    have hre : ((psiGVM σ (H : ℝ) x : ℂ) - (x : ℂ) * (bernPos (2 * Real.pi / (H : ℝ)) : ℂ) +
          ∑ i ∈ zerosUpTo (H : ℝ), gvZeroTermM σ (H : ℝ) x (riemannXiZeros i)).re =
        psiGVM σ (H : ℝ) x - x * bernPos (2 * Real.pi / (H : ℝ)) +
          (∑ i ∈ zerosUpTo (H : ℝ), gvZeroTermM σ (H : ℝ) x (riemannXiZeros i)).re := by
      simp [Complex.mul_re]
    rw [← hre]; exact Complex.abs_re_le_norm _
  have hRe_m : |psiGVm σ (H : ℝ) x - x * bernNeg (2 * Real.pi / (H : ℝ)) +
        (∑ i ∈ zerosUpTo (H : ℝ), gvZeroTermm σ (H : ℝ) x (riemannXiZeros i)).re| ≤
      gvErrConst σ (H : ℝ) x := by
    refine le_trans ?_ hEF_m
    have hre : ((psiGVm σ (H : ℝ) x : ℂ) - (x : ℂ) * (bernNeg (2 * Real.pi / (H : ℝ)) : ℂ) +
          ∑ i ∈ zerosUpTo (H : ℝ), gvZeroTermm σ (H : ℝ) x (riemannXiZeros i)).re =
        psiGVm σ (H : ℝ) x - x * bernNeg (2 * Real.pi / (H : ℝ)) +
          (∑ i ∈ zerosUpTo (H : ℝ), gvZeroTermm σ (H : ℝ) x (riemannXiZeros i)).re := by
      simp [Complex.mul_re]
    rw [← hre]; exact Complex.abs_re_le_norm _
  have hmul_err : Real.sqrt x * (gvErrConst σ (H : ℝ) x / Real.sqrt x) = gvErrConst σ (H : ℝ) x := by
    field_simp [hsq_pos.ne']
  rw [abs_le]
  constructor
  · have hdn_mul := mul_le_mul_of_nonneg_left hDn hsq_pos.le
    have hlhs : Real.sqrt x * (Real.sqrt x * (1 - bernNeg (2 * Real.pi / (H : ℝ))) +
          gvBoxSumm σ (H : ℝ) x boxes +
          (gvMidErrConstWeighted (H : ℝ) boxes (Real.log (hi : ℝ)) + gvErrConst σ (H : ℝ) x / Real.sqrt x)) =
        x * (1 - bernNeg (2 * Real.pi / (H : ℝ))) + Real.sqrt x * gvBoxSumm σ (H : ℝ) x boxes +
          Real.sqrt x * gvMidErrConstWeighted (H : ℝ) boxes (Real.log (hi : ℝ)) + gvErrConst σ (H : ℝ) x := by
      calc Real.sqrt x * (Real.sqrt x * (1 - bernNeg (2 * Real.pi / (H : ℝ))) +
              gvBoxSumm σ (H : ℝ) x boxes +
              (gvMidErrConstWeighted (H : ℝ) boxes (Real.log (hi : ℝ)) + gvErrConst σ (H : ℝ) x / Real.sqrt x))
          = (Real.sqrt x * Real.sqrt x) * (1 - bernNeg (2 * Real.pi / (H : ℝ))) +
              Real.sqrt x * gvBoxSumm σ (H : ℝ) x boxes +
              Real.sqrt x * gvMidErrConstWeighted (H : ℝ) boxes (Real.log (hi : ℝ)) +
              Real.sqrt x * (gvErrConst σ (H : ℝ) x / Real.sqrt x) := by ring
        _ = _ := by rw [hsq_sq, hmul_err]
    rw [hlhs] at hdn_mul
    linarith [(abs_le.mp hRe_m).1, (abs_le.mp hMid_m).2, hSandLo, hdn_mul]
  · have hup_mul := mul_le_mul_of_nonneg_left hUp hsq_pos.le
    have hlhs : Real.sqrt x * (Real.sqrt x * (bernPos (2 * Real.pi / (H : ℝ)) - 1) -
          gvBoxSumM σ (H : ℝ) x boxes +
          (gvMidErrConstWeighted (H : ℝ) boxes (Real.log (hi : ℝ)) + gvErrConst σ (H : ℝ) x / Real.sqrt x)) =
        x * (bernPos (2 * Real.pi / (H : ℝ)) - 1) - Real.sqrt x * gvBoxSumM σ (H : ℝ) x boxes +
          Real.sqrt x * gvMidErrConstWeighted (H : ℝ) boxes (Real.log (hi : ℝ)) + gvErrConst σ (H : ℝ) x := by
      calc Real.sqrt x * (Real.sqrt x * (bernPos (2 * Real.pi / (H : ℝ)) - 1) -
              gvBoxSumM σ (H : ℝ) x boxes +
              (gvMidErrConstWeighted (H : ℝ) boxes (Real.log (hi : ℝ)) + gvErrConst σ (H : ℝ) x / Real.sqrt x))
          = (Real.sqrt x * Real.sqrt x) * (bernPos (2 * Real.pi / (H : ℝ)) - 1) -
              Real.sqrt x * gvBoxSumM σ (H : ℝ) x boxes +
              Real.sqrt x * gvMidErrConstWeighted (H : ℝ) boxes (Real.log (hi : ℝ)) +
              Real.sqrt x * (gvErrConst σ (H : ℝ) x / Real.sqrt x) := by ring
        _ = _ := by rw [hsq_sq, hmul_err]
    rw [hlhs] at hup_mul
    linarith [(abs_le.mp hRe_M).2, (abs_le.mp hMid_M).1, hSandHi, hup_mul]

/-- **Pointwise-Coupled `1/γ`-Weighted `Buthe.PsiBoundOn (10^18) (10^19)` for ANY `H ∈ [2 × 10¹⁰, 4 × 10¹⁰]`**:
    Couples the exact local static main-term shift `√x * (bernPos (2π/H) - 1)` (resp. `1 - bernNeg`)
    with `-gvBoxSumM` (resp. `+gvBoxSumm`) AT THE SAME POINT `x`, using only the uniform contour
    residual bound `gvErrConst / √x ≤ 1 / 10000` (`gvErrConst_div_sqrt_le_1e_4`).
    Unlike a uniform top-decade cap (`≤ 0.62`, which fails near `x ≈ 1.325e18` where full-table
    oscillation exceeds `0.7282` while the local static term is only `~0.115`), this preserves the
    full local headroom `9399 / 10000` at every `x ∈ (10¹⁸, 10¹⁹]`. -/
theorem psiBoundOn_1e18_1e19_pointwise_OAI_RH
    {H : ℕ} (hHLo : 20000000000 ≤ (H : ℝ)) (hHHi : (H : ℝ) ≤ 40000000000)
    {boxes : List Buthe.ZeroBox}
    (hval : ValidWideZeroList 0 H boxes)
    (hBound : ∀ x : ℝ, ((10 ^ 18 : ℕ) : ℝ) < x → x ≤ ((10 ^ 19 : ℕ) : ℝ) →
      let σ := 1 + 1 / Real.log x
      let midErr := gvMidErrConstWeighted (H : ℝ) boxes (Real.log ((10 ^ 19 : ℕ) : ℝ));
      Real.sqrt x * (bernPos (2 * Real.pi / (H : ℝ)) - 1) -
          gvBoxSumM σ (H : ℝ) x boxes + midErr ≤ 9399 / 10000 ∧
      Real.sqrt x * (1 - bernNeg (2 * Real.pi / (H : ℝ))) +
          gvBoxSumm σ (H : ℝ) x boxes + midErr ≤ 9399 / 10000) :
    Buthe.PsiBoundOn (10 ^ 18) (10 ^ 19) := by
  refine psiBoundOn_of_validWideZeroList_bandlimited_weighted_OAI_RH (by linarith) hval (by norm_num) ?_
  intro x hlo hhi
  have hErr := gvErrConst_div_sqrt_le_1e_4 hlo hhi hHLo hHHi
  have ⟨hU, hD⟩ := hBound x hlo hhi
  constructor <;> linarith

/-- **Pointwise Local-Floor Variant using Elementary Rational Static Bounds**:
    Replaces `bernPos (2π/H) - 1` by `31416/10000 / H + 5 / H^2` and `1 - bernNeg (2π/H)` by
    `31416/10000 / H`, so any dyadic / interval-FFT verifier pays only `√(e^b) * π / H` on each
    local log-interval `[a, b]`! -/
theorem psiBoundOn_1e18_1e19_pointwise_localFloor_OAI_RH
    {H : ℕ} (hHLo : 20000000000 ≤ (H : ℝ)) (hHHi : (H : ℝ) ≤ 40000000000)
    {boxes : List Buthe.ZeroBox}
    (hval : ValidWideZeroList 0 H boxes)
    (hBound : ∀ x : ℝ, ((10 ^ 18 : ℕ) : ℝ) < x → x ≤ ((10 ^ 19 : ℕ) : ℝ) →
      let σ := 1 + 1 / Real.log x
      let midErr := gvMidErrConstWeighted (H : ℝ) boxes (Real.log ((10 ^ 19 : ℕ) : ℝ));
      Real.sqrt x * (31416 / 10000 / (H : ℝ) + 5 / (H : ℝ) ^ 2) -
          gvBoxSumM σ (H : ℝ) x boxes + midErr ≤ 9399 / 10000 ∧
      Real.sqrt x * (31416 / 10000 / (H : ℝ)) +
          gvBoxSumm σ (H : ℝ) x boxes + midErr ≤ 9399 / 10000) :
    Buthe.PsiBoundOn (10 ^ 18) (10 ^ 19) := by
  refine psiBoundOn_1e18_1e19_pointwise_OAI_RH hHLo hHHi hval fun x hlo hhi => ?_
  have hHpos : (0 : ℝ) < (H : ℝ) := by linarith
  have ha_pos : 0 < 2 * Real.pi / (H : ℝ) := by positivity
  have hpi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have ha_le1 : 2 * Real.pi / (H : ℝ) ≤ 1 := by rw [div_le_one hHpos]; linarith
  have hsq_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hbM : bernPos (2 * Real.pi / (H : ℝ)) - 1 ≤ 31416 / 10000 / (H : ℝ) + 5 / (H : ℝ) ^ 2 := by
    have h1 := bernPos_sub_one_le ha_pos ha_le1
    have h2 : (2 * Real.pi / (H : ℝ)) / 2 ≤ 31416 / 10000 / (H : ℝ) := by
      rw [show (2 * Real.pi / (H : ℝ)) / 2 = Real.pi / (H : ℝ) by ring]
      exact div_le_div_of_nonneg_right hpi.le hHpos.le
    have h3 : (2 * Real.pi / (H : ℝ)) ^ 2 / 8 ≤ 5 / (H : ℝ) ^ 2 := by
      rw [show (2 * Real.pi / (H : ℝ)) ^ 2 / 8 = (Real.pi ^ 2 / 2) / (H : ℝ) ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (sq_nonneg _)
    linarith
  have hbm : 1 - bernNeg (2 * Real.pi / (H : ℝ)) ≤ 31416 / 10000 / (H : ℝ) := by
    have h1 := one_sub_bernNeg_le ha_pos
    have h2 : (2 * Real.pi / (H : ℝ)) / 2 ≤ 31416 / 10000 / (H : ℝ) := by
      rw [show (2 * Real.pi / (H : ℝ)) / 2 = Real.pi / (H : ℝ) by ring]
      exact div_le_div_of_nonneg_right hpi.le hHpos.le
    linarith
  have ⟨hU, hD⟩ := hBound x hlo hhi
  have hmM := mul_le_mul_of_nonneg_left hbM hsq_nn
  have hmm := mul_le_mul_of_nonneg_left hbm hsq_nn
  constructor <;> linarith

/-- **DEPRECATED (Unsatisfiable Uniform Cap on `(10¹⁸, 10¹⁹]`)**:
    Applies the worst-case `x = 10¹⁹` static shift (`0.32`) uniformly across `(10¹⁸, 10¹⁹]`, leaving
    only `0.62` for oscillation + `midErr`; however, real full-table oscillation near `x ≈ 1.325e18`
    exceeds `0.7282` (where the actual static shift is only `~0.115`).
    Use `psiBoundOn_1e18_1e19_pointwise_OAI_RH` instead! -/
@[deprecated psiBoundOn_1e18_1e19_pointwise_OAI_RH (since := "2026-12-15")]
theorem psiBoundOn_1e18_1e19_weighted_H315e8
    {boxes : List Buthe.ZeroBox}
    (hval : ValidWideZeroList 0 31500000000 boxes)
    (hOsc : ∀ x : ℝ, ((10 ^ 18 : ℕ) : ℝ) < x → x ≤ ((10 ^ 19 : ℕ) : ℝ) →
      let σ := 1 + 1 / Real.log x
      let midErr := gvMidErrConstWeighted ((31500000000 : ℕ) : ℝ) boxes (Real.log ((10 ^ 19 : ℕ) : ℝ));
      -gvBoxSumM σ ((31500000000 : ℕ) : ℝ) x boxes + midErr ≤ 62 / 100 ∧
       gvBoxSumm σ ((31500000000 : ℕ) : ℝ) x boxes + midErr ≤ 62 / 100) :
    Buthe.PsiBoundOn (10 ^ 18) (10 ^ 19) := by
  refine psiBoundOn_of_validWideZeroList_bandlimited_weighted_OAI_RH (by norm_num) hval (by norm_num) ?_
  intro x hlo hhi
  have ⟨hF1, hF2⟩ := gv_static_floor_1e19_H315e8 hlo hhi
  have ⟨hO1, hO2⟩ := hOsc x hlo hhi
  constructor <;> linarith

/-- **DEPRECATED (Unsatisfiable Uniform Cap on `(10¹⁸, 10¹⁹]`)**:
    Use `psiBoundOn_1e18_1e19_pointwise_OAI_RH` instead! -/
@[deprecated psiBoundOn_1e18_1e19_pointwise_OAI_RH (since := "2026-12-15")]
theorem psiBoundOn_1e18_1e19_weighted_H22e9
    {boxes : List Buthe.ZeroBox}
    (hval : ValidWideZeroList 0 22000000000 boxes)
    (hOsc : ∀ x : ℝ, ((10 ^ 18 : ℕ) : ℝ) < x → x ≤ ((10 ^ 19 : ℕ) : ℝ) →
      let σ := 1 + 1 / Real.log x
      let midErr := gvMidErrConstWeighted ((22000000000 : ℕ) : ℝ) boxes (Real.log ((10 ^ 19 : ℕ) : ℝ));
      -gvBoxSumM σ ((22000000000 : ℕ) : ℝ) x boxes + midErr ≤ 48 / 100 ∧
       gvBoxSumm σ ((22000000000 : ℕ) : ℝ) x boxes + midErr ≤ 48 / 100) :
    Buthe.PsiBoundOn (10 ^ 18) (10 ^ 19) := by
  refine psiBoundOn_of_validWideZeroList_bandlimited_weighted_OAI_RH (by norm_num) hval (by norm_num) ?_
  intro x hlo hhi
  have ⟨hF1, hF2⟩ := gv_static_floor_1e19_H22e9 hlo hhi
  have ⟨hO1, hO2⟩ := hOsc x hlo hhi
  constructor <;> linarith

/-- **DEPRECATED (Unsatisfiable Uniform Cap on `(10¹⁸, 10¹⁹]`)**:
    Use `psiBoundOn_1e18_1e19_pointwise_OAI_RH` instead! -/
@[deprecated psiBoundOn_1e18_1e19_pointwise_OAI_RH (since := "2026-12-15")]
theorem psiBoundOn_1e18_1e19_weighted_H20e9
    {boxes : List Buthe.ZeroBox}
    (hval : ValidWideZeroList 0 20000000000 boxes)
    (hOsc : ∀ x : ℝ, ((10 ^ 18 : ℕ) : ℝ) < x → x ≤ ((10 ^ 19 : ℕ) : ℝ) →
      let σ := 1 + 1 / Real.log x
      let midErr := gvMidErrConstWeighted ((20000000000 : ℕ) : ℝ) boxes (Real.log ((10 ^ 19 : ℕ) : ℝ));
      -gvBoxSumM σ ((20000000000 : ℕ) : ℝ) x boxes + midErr ≤ 44 / 100 ∧
       gvBoxSumm σ ((20000000000 : ℕ) : ℝ) x boxes + midErr ≤ 44 / 100) :
    Buthe.PsiBoundOn (10 ^ 18) (10 ^ 19) := by
  refine psiBoundOn_of_validWideZeroList_bandlimited_weighted_OAI_RH (by norm_num) hval (by norm_num) ?_
  intro x hlo hhi
  have ⟨hF1, hF2⟩ := gv_static_floor_1e19_H20e9 hlo hhi
  have ⟨hO1, hO2⟩ := hOsc x hlo hhi
  constructor <;> linarith

end
end Buthe.Opt.Stage3BandlimitedWeighted
