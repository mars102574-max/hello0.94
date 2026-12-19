import Psi094.Tail.Base

namespace Psi094.Tail
open Complex Real MeasureTheory Filter Set Topology ArithmeticFunction Buthe
open Buthe.Opt.Stage3Perron Buthe.Opt.Stage3ContourBounds Buthe.Opt.Stage3ExplicitFormula
open Buthe.Opt.Stage3Bandlimited Buthe.Opt.Stage3BandlimitedFormula
open Buthe.Opt.Stage3BandlimitedMain Buthe.Opt.Stage3BandlimitedCert
open Buthe.Opt.OAIRHBridge OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Real
open Buthe.Opt.Stage3BandlimitedWeighted

set_option maxHeartbeats 0
noncomputable section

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

theorem partial_sub_boxes_le {σ x Tmax : ℝ}
    (hσ1 : 0 < σ) (hσ2 : σ ≤ 2) (hx : 1 ≤ x) (ht : Real.log x ≤ Tmax)
    {A H : ℕ} (hAH : A ≤ H) (hH : 200 ≤ (H : ℝ))
    {boxes : List Buthe.ZeroBox} (hval : ValidWideZeroList 0 A boxes) :
    |(∑ i ∈ zerosUpTo (A : ℝ), gvZeroTermM σ (H : ℝ) x (riemannXiZeros i)).re -
      Real.sqrt x * gvBoxSumM σ (H : ℝ) x boxes| ≤
      Real.sqrt x * gvMidErrConstWeighted (H : ℝ) boxes Tmax ∧
    |(∑ i ∈ zerosUpTo (A : ℝ), gvZeroTermm σ (H : ℝ) x (riemannXiZeros i)).re -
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
  set I_pos := (zerosUpTo (A : ℝ)).filter (fun i => 0 < (riemannXiZeros i).im)
  set I_neg := (zerosUpTo (A : ℝ)).filter (fun i => (riemannXiZeros i).im < 0)
  have hdisj : Disjoint I_pos I_neg := Finset.disjoint_left.mpr fun i h1 h2 => by
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hun : zerosUpTo (A : ℝ) = I_pos ∪ I_neg := by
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
  have hmem_Ipos : ∀ i, i ∈ I_pos ↔ 0 < (riemannXiZeros i).im ∧ (riemannXiZeros i).im ≤ (A : ℝ) := fun i => by
    simp only [I_pos, Finset.mem_filter, mem_zerosUpTo]
    exact ⟨fun ⟨hab, hpos⟩ => ⟨hpos, by rwa [abs_of_pos hpos] at hab⟩,
      fun ⟨hpos, hle⟩ => ⟨by rwa [abs_of_pos hpos], hpos⟩⟩
  have hmem_Zpos : ∀ z : ℂ, z ∈ Z_pos ↔ Buthe.IsZeroInBand 0 A z := fun z => by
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
      Buthe.IsZeroInBand 0 A (zOfBox b hb) ∧ b.contains (zOfBox b hb) :=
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
      |(∑ i ∈ zerosUpTo (A : ℝ), T (riemannXiZeros i)).re -
        Real.sqrt x * (2 * (boxes.map fun b => (b.multiplicity : ℝ) *
          (Complex.exp (((boxClampedMid (H : ℝ) b * Real.log x : ℝ) : ℂ) * I) *
            K ((1 / 2 : ℂ) + (boxClampedMid (H : ℝ) b : ℂ) * I)).re).sum)| ≤
        Real.sqrt x * gvMidErrConstWeighted (H : ℝ) boxes Tmax := by
    intro T K hT_conj hT_pos hLipUnif hLipW
    have hRe_eq : (∑ i ∈ zerosUpTo (A : ℝ), T (riemannXiZeros i)).re =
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
      have hz_leH : (zOfBox b.1 b.2).im ≤ (H : ℝ) := hband.2.2.2.1.trans (by exact_mod_cast hAH)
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


#print axioms partial_sub_boxes_le

end
end Psi094.Tail
