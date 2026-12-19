import Opt.Stage3BandlimitedFormula

/-!
# Stage 3 Chirre–Helfgott (2025) / Graham–Vaaler (1981) Zero-Tail Explicit Formula & `Buthe.PsiBoundOn`

Completes the fully verified, zero-tail bandlimited Stage-3 explicit formula driven by
**OpenAI Family 384** (`OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis`) and
ANY certified wide-box Stage-2 zero list (`ValidWideZeroList 0 H boxes`, `H ≥ 200`):

1. **Unified Three-Rectangle Contour Shift (`explicit_formula_gv_core`)**:
   Shifts the finite-band vertical integral `[-H, H]` along `Re(s) = σ ∈ (1, 2]` to `Re(s) = -3/2`
   across three fixed finite rectangles `[-3/2, σ] × [y₀, H']`, `[-3/2, σ] × [-H', -y₀]`,
   and `[-3/2, σ] × [-y₀, y₀]` (`y₀ ∈ [2, 11/4]`, `H' ∈ [H - 1, H - 1/4]`):
   - **NO infinite height limit `H_k → ∞`**!
   - **ZERO zero-sum tail above `H`**!
   - Main term: `x * bernPos (2π / H)` (majorant) and `x * bernNeg (2π / H)` (minorant),
     giving sharp shift `π √x / H` (`0.3154 √x` at `x = 10¹⁹, H = 3.15 × 10¹⁰` — **`4.7×` more
     headroom than Hann + Abel**!).
   - All residual edge terms are `O(x (log H)² / H² + H log H / x^(3/2))` (`< 0.006 √x` at `10¹⁹`).
2. **Master Bandlimited Zero-Tail Stage-3 Theorems**:
   - `psiBoundOn_of_validWideZeroList_bandlimited_OAI_RH : Buthe.PsiBoundOn lo hi`
   - `psiBoundOn_of_validZeroList_bandlimited_OAI_RH : Buthe.PsiBoundOn lo hi`
   Automatically chooses `σ = 1 + 1 / log x` (`x^σ = e · x`, `1 < σ < 2` for `x ≥ 3`),
   with **ZERO `sorry`**, **ZERO custom `axiom`**, **ZERO `native_decide`**.
-/

namespace Buthe.Opt.Stage3BandlimitedMain

open Complex Real MeasureTheory Filter Set Topology ArithmeticFunction Buthe
open Buthe.Opt.Stage3Perron Buthe.Opt.Stage3ContourBounds Buthe.Opt.Stage3ExplicitFormula
open Buthe.Opt.Stage3Bandlimited Buthe.Opt.Stage3BandlimitedFormula Buthe.Opt.OAIRHBridge
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Real

noncomputable section

/-! ### 1. Residue Helpers & Non-Vanishing on `[-3/2, 0)` -/

private lemma logDeriv_riemannZeta_eq_xi_sub' {z₀ : ℂ} (hre0 : 0 < z₀.re) :
    ∀ᶠ s in 𝓝[≠] z₀,
      riemannXi s ≠ 0 → s ≠ 1 →
        logDeriv riemannZeta s =
          logDeriv riemannXi s - 1 / s - 1 / (s - 1) - logDeriv Gammaℝ s := by
  filter_upwards [nhdsWithin_le_nhds ((Complex.isOpen_re_gt 0).mem_nhds hre0)] with s hs hξ hs1
  have hs0 : s ≠ 0 := fun h => by subst h; simp at hs
  have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hΓ : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have hζne : riemannZeta s ≠ 0 := by
    intro h0; exact hξ (by rw [riemannXi_eq_prefactor_mul hs0 hs1 hΓ, h0, mul_zero])
  have hEq : riemannXi =ᶠ[𝓝 s] fun w => (1 / 2) * (w * (w - 1)) * Gammaℝ w * riemannZeta w := by
    have hU : IsOpen ({w : ℂ | 0 < w.re} ∩ {w : ℂ | w ≠ 1}) :=
      (Complex.isOpen_re_gt 0).inter isOpen_ne
    filter_upwards [hU.mem_nhds ⟨hs, hs1⟩] with w hw
    exact riemannXi_eq_prefactor_mul (fun h => by have := hw.1; rw [h] at this; simp at this) hw.2
      (Gammaℝ_ne_zero_of_re_pos hw.1)
  have hlogeq : logDeriv riemannXi s =
      logDeriv (fun w => (1 / 2) * (w * (w - 1)) * Gammaℝ w * riemannZeta w) s := by
    rw [logDeriv_apply, logDeriv_apply, hEq.deriv_eq, hEq.self_of_nhds]
  have hdΓ : DifferentiableAt ℂ Gammaℝ s := (Complex.analyticAt_Gammaℝ hs).differentiableAt
  have hdA : DifferentiableAt ℂ (fun w : ℂ => (1 / 2) * (w * (w - 1))) s := by fun_prop
  have hAne : ((1 / 2 : ℂ) * (s * (s - 1))) ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero hs0 hsm1)
  have hA : logDeriv (fun w : ℂ => (1 / 2) * (w * (w - 1))) s = 1 / s + 1 / (s - 1) := by
    have hda : HasDerivAt (fun w : ℂ => (1 / 2 : ℂ) * (w * (w - 1))) (1 / 2 * (1 * (s - 1) + s * 1)) s :=
      ((hasDerivAt_id s).mul ((hasDerivAt_id s).sub_const 1)).const_mul (1 / 2)
    rw [logDeriv_apply, hda.deriv]; field_simp [hs0, hsm1]
  rw [hlogeq,
    logDeriv_fun_mul (f := fun w => (1 / 2 : ℂ) * (w * (w - 1)) * Gammaℝ w) (g := riemannZeta)
      s (mul_ne_zero hAne hΓ) hζne (hdA.mul hdΓ) (differentiableAt_riemannZeta hs1),
    logDeriv_fun_mul (f := fun w => (1 / 2 : ℂ) * (w * (w - 1))) (g := Gammaℝ)
      s hAne hΓ hdA hdΓ, hA]
  ring

private lemma residue_gv_at_one {K : ℂ → ℂ} (hK : ContinuousAt K 1) (t : ℝ) :
    Tendsto (fun s : ℂ =>
        ((-logDeriv riemannZeta s) * Complex.exp (s * (t : ℂ)) * K s) * (s - 1))
      (𝓝[≠] 1) (𝓝 (Complex.exp (t : ℂ) * K 1)) := by
  have hξ1 : riemannXi 1 ≠ 0 := by rw [riemannXi_one]; norm_num
  have hΓ1 : Gammaℝ 1 ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp)
  have hAnξ : AnalyticAt ℂ riemannXi 1 := analyticOnNhd_riemannXi 1 (Set.mem_univ _)
  have hAnΓ : AnalyticAt ℂ Gammaℝ 1 := Complex.analyticAt_Gammaℝ (by simp)
  have hCont_reg : ContinuousAt
      (fun s : ℂ => -logDeriv riemannXi s + 1 / s + logDeriv Gammaℝ s) 1 := by
    have c1 : ContinuousAt (logDeriv riemannXi) 1 := (hAnξ.deriv.div hAnξ hξ1).continuousAt
    have c2 : ContinuousAt (fun s : ℂ => (1 : ℂ) / s) 1 :=
      continuousAt_const.div continuousAt_id (by norm_num)
    have c3 : ContinuousAt (logDeriv Gammaℝ) 1 := (hAnΓ.deriv.div hAnΓ hΓ1).continuousAt
    exact (c1.neg.add c2).add c3
  have h1 : Tendsto (fun s : ℂ => (-logDeriv riemannZeta s) * (s - 1)) (𝓝[≠] 1) (𝓝 1) := by
    have ht : Tendsto (fun s : ℂ =>
        1 + (s - 1) * (-logDeriv riemannXi s + 1 / s + logDeriv Gammaℝ s)) (𝓝[≠] 1) (𝓝 1) := by
      have h0 : Tendsto (fun s : ℂ => s - 1) (𝓝[≠] 1) (𝓝 0) := by
        have hc : ContinuousAt (fun s : ℂ => s - 1) 1 := by fun_prop
        simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(1 : ℂ)}ᶜ))
      have hm := h0.mul (hCont_reg.tendsto.mono_left nhdsWithin_le_nhds)
      rw [zero_mul] at hm
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).add hm
    refine ht.congr' ?_
    filter_upwards [logDeriv_riemannZeta_eq_xi_sub' (z₀ := 1) (by simp),
      nhdsWithin_le_nhds (hAnξ.continuousAt.eventually_ne hξ1),
      self_mem_nhdsWithin] with s hEq hξs hs1
    have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    rw [hEq hξs hs1]
    field_simp [hsm1]; ring
  have h2 : Tendsto (fun s : ℂ => Complex.exp (s * (t : ℂ)) * K s) (𝓝[≠] 1)
      (𝓝 (Complex.exp (t : ℂ) * K 1)) := by
    have hc : ContinuousAt (fun s : ℂ => Complex.exp (s * (t : ℂ)) * K s) 1 :=
      (by fun_prop : Continuous fun s : ℂ => Complex.exp (s * (t : ℂ))).continuousAt.mul hK
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hprod := h1.mul h2
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards with s
  ring

private lemma residue_gv_at_zero {A : ℂ → ℂ}
    (hA0 : Tendsto (fun s : ℂ => A s * s) (𝓝[≠] 0) (𝓝 1)) (t : ℝ) :
    Tendsto (fun s : ℂ =>
        ((-logDeriv riemannZeta s) * Complex.exp (s * (t : ℂ)) * A s) * (s - 0))
      (𝓝[≠] 0) (𝓝 (-logDeriv riemannZeta 0)) := by
  have hζ0 : riemannZeta 0 ≠ 0 := by rw [riemannZeta_zero]; norm_num
  have hOpen : DifferentiableOn ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
    fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
  have hAn : AnalyticAt ℂ riemannZeta 0 := hOpen.analyticAt (isOpen_compl_singleton.mem_nhds (by norm_num))
  have hc : ContinuousAt (fun s : ℂ => (-logDeriv riemannZeta s) * Complex.exp (s * (t : ℂ))) 0 :=
    (hAn.deriv.div hAn hζ0).continuousAt.neg.mul
      (by fun_prop : Continuous fun s : ℂ => Complex.exp (s * (t : ℂ))).continuousAt
  have ht : Tendsto (fun s : ℂ => (-logDeriv riemannZeta s) * Complex.exp (s * (t : ℂ)))
      (𝓝[≠] 0) (𝓝 (-logDeriv riemannZeta 0)) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hprod := ht.mul hA0
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards with s
  ring

private lemma residue_gv_at_rho {K : ℂ → ℂ} {ρ : ℂ} (hρ : riemannXi ρ = 0)
    (hK : ContinuousAt K ρ) (t : ℝ) :
    Tendsto (fun s : ℂ =>
        ((-logDeriv riemannZeta s) * Complex.exp (s * (t : ℂ)) * K s) * (s - ρ))
      (𝓝[≠] ρ)
      (𝓝 (-(((MeromorphicOn.divisor riemannXi ⊤ ρ).toNat : ℂ)) * (Complex.exp (ρ * (t : ℂ)) * K ρ))) := by
  have ⟨hre0, hre1⟩ := riemannXi_re_mem_Ioo_of_eq_zero hρ
  have hρ0 : ρ ≠ 0 := fun h => by subst h; simp at hre0
  have hρ1 : ρ ≠ 1 := fun h => by subst h; simp at hre1
  have hAnξ : AnalyticAt ℂ riemannXi ρ := analyticOnNhd_riemannXi ρ (Set.mem_univ _)
  have hξ_not_ev : ¬ ∀ᶠ z in 𝓝 ρ, riemannXi z = 0 := by
    intro hev
    have h0 := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      analyticOnNhd_riemannXi isPreconnected_univ (Set.mem_univ ρ) hev
    have := h0 (Set.mem_univ (0 : ℂ))
    rw [riemannXi_zero] at this; norm_num at this
  obtain ⟨m, g, hg_an, hg_ne, hord_eq, hlogg_an, hlog_ev⟩ :=
    meromorphicOrderAt_eq_residue_logDeriv hAnξ hξ_not_ev
  have hm_eq : (MeromorphicOn.divisor riemannXi ⊤ ρ).toNat = m := by
    rw [Set.top_eq_univ, MeromorphicOn.divisor_apply analyticOnNhd_riemannXi.meromorphicOn (Set.mem_univ _), hord_eq]
    simp
  rw [hm_eq]
  have hAnΓ : AnalyticAt ℂ Gammaℝ ρ := Complex.analyticAt_Gammaℝ hre0
  have hΓρ : Gammaℝ ρ ≠ 0 := Gammaℝ_ne_zero_of_re_pos hre0
  have hCont_reg : ContinuousAt
      (fun s : ℂ => -logDeriv g s + 1 / s + 1 / (s - 1) + logDeriv Gammaℝ s) ρ := by
    have c1 : ContinuousAt (logDeriv g) ρ := hlogg_an.continuousAt
    have c2 : ContinuousAt (fun s : ℂ => (1 : ℂ) / s) ρ :=
      continuousAt_const.div continuousAt_id hρ0
    have c3 : ContinuousAt (fun s : ℂ => (1 : ℂ) / (s - 1)) ρ :=
      continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hρ1)
    have c4 : ContinuousAt (logDeriv Gammaℝ) ρ := (hAnΓ.deriv.div hAnΓ hΓρ).continuousAt
    exact ((c1.neg.add c2).add c3).add c4
  have h1 : Tendsto (fun s : ℂ => (-logDeriv riemannZeta s) * (s - ρ)) (𝓝[≠] ρ) (𝓝 (-(m : ℂ))) := by
    have ht : Tendsto (fun s : ℂ =>
        -(m : ℂ) + (s - ρ) * (-logDeriv g s + 1 / s + 1 / (s - 1) + logDeriv Gammaℝ s))
        (𝓝[≠] ρ) (𝓝 (-(m : ℂ))) := by
      have h0 : Tendsto (fun s : ℂ => s - ρ) (𝓝[≠] ρ) (𝓝 0) := by
        have hc : ContinuousAt (fun s : ℂ => s - ρ) ρ := by fun_prop
        simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {ρ}ᶜ))
      have hm := h0.mul (hCont_reg.tendsto.mono_left nhdsWithin_le_nhds)
      rw [zero_mul] at hm
      simpa using (tendsto_const_nhds (x := -(m : ℂ))).add hm
    refine ht.congr' ?_
    have hξ_ne_punct : ∀ᶠ s in 𝓝[≠] ρ, riemannXi s ≠ 0 := by
      have hfac := hAnξ.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hξ_not_ev
      obtain ⟨k, g', hg'_an, hg'_ne, hfg'⟩ := hfac
      filter_upwards [nhdsWithin_le_nhds hfg',
        nhdsWithin_le_nhds (hg'_an.continuousAt.eventually_ne hg'_ne),
        self_mem_nhdsWithin] with s hfs hgs (hsne : s ≠ ρ)
      rw [hfs, smul_eq_mul]
      exact mul_ne_zero (pow_ne_zero k (sub_ne_zero.mpr hsne)) hgs
    filter_upwards [logDeriv_riemannZeta_eq_xi_sub' hre0, hξ_ne_punct, hlog_ev,
      nhdsWithin_le_nhds (isOpen_ne.mem_nhds hρ1), self_mem_nhdsWithin] with s hEq hξs hlog hs1 (hsρ : s ≠ ρ)
    have hsub : s - ρ ≠ 0 := sub_ne_zero.mpr hsρ
    rw [hEq hξs hs1, hlog]
    field_simp [hsub]; ring
  have h2 : Tendsto (fun s : ℂ => Complex.exp (s * (t : ℂ)) * K s) (𝓝[≠] ρ)
      (𝓝 (Complex.exp (ρ * (t : ℂ)) * K ρ)) :=
    ((by fun_prop : Continuous fun s : ℂ => Complex.exp (s * (t : ℂ))).continuousAt.mul hK).tendsto.mono_left
      nhdsWithin_le_nhds
  have hprod := h1.mul h2
  refine hprod.congr' ?_
  filter_upwards with s
  ring

private lemma riemannZeta_ne_zero_of_re_mem_neg_three_halves_zero' {z : ℂ}
    (hre1 : -(3 / 2 : ℝ) ≤ z.re) (hre2 : z.re < 0) (him : z.im = 0) :
    riemannZeta z ≠ 0 := by
  have h1z_re : 1 < (1 - z).re := by simp; linarith
  have h1z_le : (1 - z).re ≤ 5 / 2 := by simp; linarith
  have hfe := riemannZeta_one_sub (s := 1 - z)
    (fun n hn => by have := congrArg Complex.re hn; simp at this; linarith)
    (fun h => by have := congrArg Complex.re h; simp at this; linarith)
  rw [sub_sub_cancel] at hfe
  rw [hfe]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_) ?_)
    (riemannZeta_ne_zero_of_one_lt_re h1z_re)
  · rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne')]
    exact Complex.exp_ne_zero _
  · exact Complex.Gamma_ne_zero_of_re_pos (by linarith)
  · intro hc
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hc
    have hre := congrArg Complex.re hk
    have h1z_im : (1 - z).im = 0 := by simp [him]
    simp only [Complex.div_ofNat_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.add_re, Complex.intCast_re,
      show ((2 : ℂ)).re = 2 by norm_num, show ((2 : ℂ)).im = 0 by norm_num,
      show ((1 : ℂ)).re = 1 by norm_num] at hre
    have h2k : (1 - z).re = 2 * (k : ℝ) + 1 := by
      have : Real.pi * (1 - z).re = Real.pi * (2 * (k : ℝ) + 1) := by linarith
      exact mul_left_cancel₀ Real.pi_ne_zero this
    have hk_gt : (0 : ℝ) < (k : ℝ) := by linarith
    have hk_lt : (k : ℝ) < 1 := by linarith
    have hk1 : (0 : ℤ) < k := by exact_mod_cast hk_gt
    have hk2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
    omega

/-! ### 2. Unified Three-Rectangle Contour Shift (`explicit_formula_gv_core`) -/

/-- Explicit residual error constant of the Graham–Vaaler zero-tail explicit formula
    (using exact `∫_{-3/2}^σ x^u du ≤ x^σ / log x` on the horizontal edges).
    At `x = 10¹⁹, H = 3.15 × 10¹⁰, σ = 1 + 1 / log x`, `gvErrConst σ H x / √x < 0.000025`
    (`250×` tighter than the unintegrated bound!). -/
def gvErrConst (σ H x : ℝ) : ℝ :=
  2 +
  (x ^ σ / H ^ 2) *
    (700 * (1 / (σ - 1) + 8) +
      37000000 / Real.log x +
      35000 * (Real.log (H + 3) + 25) ^ 2 / Real.log x) +
  2 * H * (14 + Real.log (3 + H)) / x ^ (3 / 2 : ℝ) +
  (Real.sqrt x / H ^ 2) * (100000 + 320 * (6 * Real.log (H + 3) + 120))

private lemma mem_I_band_iff_lt (c d : ℝ) (hcd : c < d) (hmax : max |c| |d| ≤ H)
    (i : RiemannXiZerosIndex) :
    i ∈ (finite_setOf_norm_riemannXiZeros_le (H + 1)).toFinset.filter
        (fun j => c < (riemannXiZeros j).im ∧ (riemannXiZeros j).im < d) ↔
      c < (riemannXiZeros i).im ∧ (riemannXiZeros i).im < d := by
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, and_iff_right_iff_imp]
  rintro ⟨hc, hd⟩
  have habs : |(riemannXiZeros i).im| ≤ H := by
    rw [abs_le]
    have h1 : -H ≤ c := by linarith [neg_abs_le c, le_max_left |c| |d|]
    have h2 : d ≤ H := by linarith [le_abs_self d, le_max_right |c| |d|]
    exact ⟨by linarith, by linarith⟩
  calc ‖riemannXiZeros i‖ ≤ |(riemannXiZeros i).re| + |(riemannXiZeros i).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ = 1 / 2 + |(riemannXiZeros i).im| := by
        rw [riemannXiZeros_re_eq_half i, abs_of_pos (by norm_num)]
    _ ≤ H + 1 := by linarith

private lemma riemannXi_mem_support_of_zero {z : ℂ} (hξ : riemannXi z = 0) :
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

set_option maxHeartbeats 1200000 in
/-- **Unified Zero-Tail Three-Rectangle Contour Shift** (shared by both majorant `gvM` and
    minorant `gvm`): shifts the finite-band right vertical integral `[-H, H]` on `Re(s) = σ`
    to `Re(s) = -3/2` with NO infinite height limit and ZERO zero tail above `H`. -/
theorem explicit_formula_gv_core {σ H x : ℝ}
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (hH : 200 ≤ H) (hx : 3 ≤ x)
    (A B K_pos K_neg : ℂ → ℂ)
    (hK_pos : ∀ s, K_pos s = A s + B s)
    (hK_neg : ∀ s, K_neg s = A s - B s)
    (hA_res0 : Tendsto (fun s : ℂ => A s * s) (𝓝[≠] 0) (𝓝 1))
    (hA_diff : ∀ s : ℂ, |s.im| < H → s ≠ 0 → DifferentiableAt ℂ A s)
    (hK_pos_diff : ∀ s : ℂ, 0 < s.im → s.im < H → DifferentiableAt ℂ K_pos s)
    (hK_neg_diff : ∀ s : ℂ, -H < s.im → s.im < 0 → DifferentiableAt ℂ K_neg s)
    (hA_cont_sigma : Continuous (fun y : ℝ => A ((σ : ℂ) + (y : ℂ) * I)))
    (hB_cont_sigma : Continuous (fun y : ℝ => B ((σ : ℂ) + (y : ℂ) * I)))
    (hB_small : ∀ s : ℂ, ‖s‖ ≤ 6 → ‖B s‖ ≤ 460 / H ^ 2)
    (hTop_small : ∀ s : ℂ, -(3 / 2 : ℝ) ≤ s.re → s.re ≤ 2 → H - 1 ≤ s.im → s.im ≤ H →
      s ≠ (H : ℂ) * I → ‖K_pos s‖ ≤ 320 / H ^ 2)
    (hBot_small : ∀ s : ℂ, -(3 / 2 : ℝ) ≤ s.re → s.re ≤ 2 → -H ≤ s.im → s.im ≤ -(H - 1) →
      s ≠ -((H : ℂ) * I) → ‖K_neg s‖ ≤ 320 / H ^ 2)
    (hLeft_bound : ∀ y : ℝ, |y| ≤ H →
      ‖A (-(3 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ 4 ∧
      ‖K_pos (-(3 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ 4 ∧
      ‖K_neg (-(3 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ 4) :
    ‖((∫ y in (-H)..0, (-logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)) *
          Complex.exp (((σ : ℂ) + (y : ℂ) * I) * (Real.log x : ℂ)) *
          K_neg ((σ : ℂ) + (y : ℂ) * I)) / (2 * (Real.pi : ℂ)) +
      (∫ y in (0 : ℝ)..H, (-logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)) *
          Complex.exp (((σ : ℂ) + (y : ℂ) * I) * (Real.log x : ℂ)) *
          K_pos ((σ : ℂ) + (y : ℂ) * I)) / (2 * (Real.pi : ℂ))) -
      (x : ℂ) * A 1 +
      ∑ i ∈ zerosUpTo H,
        Complex.exp (riemannXiZeros i * (Real.log x : ℂ)) *
          (if 0 < (riemannXiZeros i).im then K_pos (riemannXiZeros i) else K_neg (riemannXiZeros i))‖ ≤
      gvErrConst σ H x := by
  classical
  have hxPos : 0 < x := by linarith
  have hHpos : 0 < H := by linarith
  set t : ℝ := Real.log x
  have hexp_t : Complex.exp (t : ℂ) = (x : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hxPos]
  have hexp_re : ∀ (u v : ℝ), ‖Complex.exp (((u : ℂ) + (v : ℂ) * I) * (t : ℂ))‖ = x ^ u := fun u v => by
    rw [Complex.norm_exp]
    have hre : (((u : ℂ) + (v : ℂ) * I) * (t : ℂ)).re = u * t := by simp
    rw [hre, Real.rpow_def_of_pos hxPos]; congr 1; dsimp only [t]; ring
  -- Choose zero-free heights `y₀ ∈ [2, 11/4]` and `H' ∈ [H - 1, H - 1/4]`
  obtain ⟨y₀, hy₀Icc, hy₀_ne, hy₀_bound⟩ := exists_good_height_logDeriv_bound (T := 3) (by norm_num)
  obtain ⟨H', hH'Icc, hH'_ne, hH'_bound⟩ := exists_good_height_logDeriv_bound (T := H) (by linarith)
  have hy₀_lo : 2 ≤ y₀ := by linarith [hy₀Icc.1]
  have hy₀_hi : y₀ ≤ 11 / 4 := by linarith [hy₀Icc.2]
  have hH'_lo : H - 1 ≤ H' := hH'Icc.1
  have hH'_hi : H' ≤ H - 1 / 4 := hH'Icc.2
  have hy₀_lt_H' : y₀ < H' := by linarith
  have hH'_lt_H : H' < H := by linarith
  let g : ℂ → ℂ := fun s => (-logDeriv riemannZeta s) * Complex.exp (s * (t : ℂ))
  let fp : ℂ → ℂ := fun s => g s * K_pos s
  let fn : ℂ → ℂ := fun s => g s * K_neg s
  let fm : ℂ → ℂ := fun s => g s * A s
  let fB : ℂ → ℂ := fun s => g s * B s
  -- Helper: zero-index sets for each of the 3 rectangles
  set I_pos : Finset RiemannXiZerosIndex :=
    (finite_setOf_norm_riemannXiZeros_le (H + 1)).toFinset.filter
      (fun i => y₀ < (riemannXiZeros i).im ∧ (riemannXiZeros i).im < H')
  set I_neg : Finset RiemannXiZerosIndex :=
    (finite_setOf_norm_riemannXiZeros_le (H + 1)).toFinset.filter
      (fun i => -H' < (riemannXiZeros i).im ∧ (riemannXiZeros i).im < -y₀)
  set I_mid : Finset RiemannXiZerosIndex :=
    (finite_setOf_norm_riemannXiZeros_le (H + 1)).toFinset.filter
      (fun i => -y₀ < (riemannXiZeros i).im ∧ (riemannXiZeros i).im < y₀)
  have hmem_Ipos : ∀ i, i ∈ I_pos ↔ y₀ < (riemannXiZeros i).im ∧ (riemannXiZeros i).im < H' :=
    mem_I_band_iff_lt y₀ H' hy₀_lt_H' (by rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; exact max_le (by linarith) hH'_lt_H.le)
  have hmem_Ineg : ∀ i, i ∈ I_neg ↔ -H' < (riemannXiZeros i).im ∧ (riemannXiZeros i).im < -y₀ :=
    mem_I_band_iff_lt (-H') (-y₀) (by linarith) (by rw [abs_neg, abs_neg, abs_of_pos (by linarith), abs_of_pos (by linarith)]; exact max_le hH'_lt_H.le (by linarith))
  have hmem_Imid : ∀ i, i ∈ I_mid ↔ -y₀ < (riemannXiZeros i).im ∧ (riemannXiZeros i).im < y₀ :=
    mem_I_band_iff_lt (-y₀) y₀ (by linarith) (by rw [abs_neg, abs_of_pos (by linarith)]; exact max_le (by linarith) (by linarith))
  -- 1. Rectangle 1: `[-3/2, σ] × [y₀, H']` for `fp`
  have hRect1 : Rectangle.boundaryIntegral fp (-(3 / 2 : ℝ)) σ y₀ H' =
      -(∑ i ∈ I_pos, Complex.exp (riemannXiZeros i * (t : ℂ)) * K_pos (riemannXiZeros i)) := by
    set Z1 : Finset ℂ := I_pos.image riemannXiZeros
    have hmem_Z1 : ∀ z : ℂ, z ∈ Z1 ↔ riemannXi z = 0 ∧ y₀ < z.im ∧ z.im < H' := by
      intro z; simp only [Z1, Finset.mem_image, hmem_Ipos]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨riemannXiZeros_eq_zero i, hi⟩
      · rintro ⟨hξ, hi⟩
        obtain ⟨hord, hsupp⟩ := riemannXi_mem_support_of_zero hξ
        exact ⟨⟨⟨z, hsupp⟩, ⟨0, hord⟩⟩, hi, rfl⟩
    let r1 : ℂ → ℂ := fun p =>
      -(((MeromorphicOn.divisor riemannXi ⊤ p).toNat : ℂ)) * (Complex.exp (p * (t : ℂ)) * K_pos p)
    have hRes := Rectangle.residues (f := fp) (a := -(3 / 2 : ℝ)) (b := σ) (c := y₀) (d := H')
      (s := Z1) (r := r1)
      (by
        intro p hp
        obtain ⟨hξ, h1, h2⟩ := (hmem_Z1 p).mp hp
        have ⟨hre0, hre1⟩ := riemannXi_re_mem_Ioo_of_eq_zero hξ
        exact Complex.mem_reProdIm.mpr ⟨⟨by linarith, by linarith⟩, ⟨h1, h2⟩⟩)
      (by
        intro z ⟨hzR, hzS⟩
        have hR := Complex.mem_reProdIm.mp hzR
        rw [Set.uIcc_of_le (by linarith : -(3 / 2 : ℝ) ≤ σ), Set.uIcc_of_le hy₀_lt_H'.le] at hR
        have hz1 : z ≠ 1 := fun h => by subst h; simp at hR; linarith
        have hζne : riemannZeta z ≠ 0 := by
          intro hζ0
          have ⟨hre0, hre1⟩ := riemannZeta_re_mem_Ioo_of_eq_zero_of_im_ne_zero hζ0 (by linarith [hR.2.1])
          have hξ0 : riemannXi z = 0 := (riemannXi_eq_zero_iff hre0 hre1).mpr hζ0
          obtain ⟨hord, hsupp⟩ := riemannXi_mem_support_of_zero hξ0
          have hy1 : y₀ < z.im := lt_of_le_of_ne hR.2.1 fun heq =>
            hy₀_ne ⟨⟨z, hsupp⟩, ⟨0, hord⟩⟩ (by show |z.im| = y₀; rw [abs_of_pos (by linarith [hR.2.1]), heq])
          have hy2 : z.im < H' := lt_of_le_of_ne hR.2.2 fun heq =>
            hH'_ne ⟨⟨z, hsupp⟩, ⟨0, hord⟩⟩ (by show |z.im| = H'; rw [abs_of_pos (by linarith [hR.2.1]), heq])
          exact hzS (Finset.mem_coe.mpr ((hmem_Z1 z).mpr ⟨hξ0, hy1, hy2⟩))
        have hOpen : DifferentiableOn ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
          fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
        have hAnζ := hOpen.analyticAt (isOpen_compl_singleton.mem_nhds hz1)
        have hd_log : DifferentiableAt ℂ (logDeriv riemannZeta) z :=
          (hAnζ.deriv.div hAnζ hζne).differentiableAt
        have hd_exp : DifferentiableAt ℂ (fun s : ℂ => Complex.exp (s * (t : ℂ))) z := by fun_prop
        have hd_K : DifferentiableAt ℂ K_pos z := hK_pos_diff z (by linarith [hR.2.1]) (by linarith [hR.2.2])
        exact ((hd_log.neg.mul hd_exp).mul hd_K).differentiableWithinAt)
      (by
        intro p hp
        obtain ⟨hξ, h1, h2⟩ := (hmem_Z1 p).mp hp
        have hK : ContinuousAt K_pos p := (hK_pos_diff p (by linarith) (by linarith)).continuousAt
        simpa [r1, fp, g] using residue_gv_at_rho hξ hK t)
    rw [hRes]
    have hfib : ∑ i ∈ I_pos, Complex.exp (riemannXiZeros i * (t : ℂ)) * K_pos (riemannXiZeros i) =
        ∑ p ∈ Z1, ∑ _i ∈ I_pos.filter (fun i => riemannXiZeros i = p),
          Complex.exp (p * (t : ℂ)) * K_pos p := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := riemannXiZeros) (t := Z1)
        (fun i hi => Finset.mem_image_of_mem _ hi)]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    rw [hfib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [r1, Finset.sum_const, nsmul_eq_mul, neg_mul]
    congr 2
    have hcard_eq : (I_pos.filter (fun i => riemannXiZeros i = p)).card =
        (MeromorphicOn.divisor riemannXi ⊤ p).toNat := by
      rw [← ncard_setOf_riemannXiZeros_eq p]
      have hfin_p := finite_setOf_riemannXiZeros_eq p
      rw [Set.ncard_eq_toFinset_card _ hfin_p]
      congr 1; ext i
      simp only [Finset.mem_filter, hmem_Ipos, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨fun h => h.2, fun heq => ⟨by rw [heq]; exact ((hmem_Z1 p).mp hp).2, heq⟩⟩
    exact_mod_cast hcard_eq.symm
  -- 2. Rectangle 2: `[-3/2, σ] × [-H', -y₀]` for `fn`
  have hRect2 : Rectangle.boundaryIntegral fn (-(3 / 2 : ℝ)) σ (-H') (-y₀) =
      -(∑ i ∈ I_neg, Complex.exp (riemannXiZeros i * (t : ℂ)) * K_neg (riemannXiZeros i)) := by
    set Z2 : Finset ℂ := I_neg.image riemannXiZeros
    have hmem_Z2 : ∀ z : ℂ, z ∈ Z2 ↔ riemannXi z = 0 ∧ -H' < z.im ∧ z.im < -y₀ := by
      intro z; simp only [Z2, Finset.mem_image, hmem_Ineg]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨riemannXiZeros_eq_zero i, hi⟩
      · rintro ⟨hξ, hi⟩
        obtain ⟨hord, hsupp⟩ := riemannXi_mem_support_of_zero hξ
        exact ⟨⟨⟨z, hsupp⟩, ⟨0, hord⟩⟩, hi, rfl⟩
    let r2 : ℂ → ℂ := fun p =>
      -(((MeromorphicOn.divisor riemannXi ⊤ p).toNat : ℂ)) * (Complex.exp (p * (t : ℂ)) * K_neg p)
    have hRes := Rectangle.residues (f := fn) (a := -(3 / 2 : ℝ)) (b := σ) (c := -H') (d := -y₀)
      (s := Z2) (r := r2)
      (by
        intro p hp
        obtain ⟨hξ, h1, h2⟩ := (hmem_Z2 p).mp hp
        have ⟨hre0, hre1⟩ := riemannXi_re_mem_Ioo_of_eq_zero hξ
        exact Complex.mem_reProdIm.mpr ⟨⟨by linarith, by linarith⟩, ⟨h1, h2⟩⟩)
      (by
        intro z ⟨hzR, hzS⟩
        have hR := Complex.mem_reProdIm.mp hzR
        rw [Set.uIcc_of_le (by linarith : -(3 / 2 : ℝ) ≤ σ), Set.uIcc_of_le (by linarith : -H' ≤ -y₀)] at hR
        have hz1 : z ≠ 1 := fun h => by subst h; simp at hR; linarith
        have hζne : riemannZeta z ≠ 0 := by
          intro hζ0
          have ⟨hre0, hre1⟩ := riemannZeta_re_mem_Ioo_of_eq_zero_of_im_ne_zero hζ0 (by linarith [hR.2.2])
          have hξ0 : riemannXi z = 0 := (riemannXi_eq_zero_iff hre0 hre1).mpr hζ0
          obtain ⟨hord, hsupp⟩ := riemannXi_mem_support_of_zero hξ0
          have hy1 : -H' < z.im := lt_of_le_of_ne hR.2.1 fun heq =>
            hH'_ne ⟨⟨z, hsupp⟩, ⟨0, hord⟩⟩ (by show |z.im| = H'; rw [abs_of_neg (by linarith [hR.2.2]), ← heq, neg_neg])
          have hy2 : z.im < -y₀ := lt_of_le_of_ne hR.2.2 fun heq =>
            hy₀_ne ⟨⟨z, hsupp⟩, ⟨0, hord⟩⟩ (by show |z.im| = y₀; rw [abs_of_neg (by linarith [hR.2.2]), heq, neg_neg])
          exact hzS (Finset.mem_coe.mpr ((hmem_Z2 z).mpr ⟨hξ0, hy1, hy2⟩))
        have hOpen : DifferentiableOn ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
          fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
        have hAnζ := hOpen.analyticAt (isOpen_compl_singleton.mem_nhds hz1)
        have hd_log : DifferentiableAt ℂ (logDeriv riemannZeta) z :=
          (hAnζ.deriv.div hAnζ hζne).differentiableAt
        have hd_exp : DifferentiableAt ℂ (fun s : ℂ => Complex.exp (s * (t : ℂ))) z := by fun_prop
        have hd_K : DifferentiableAt ℂ K_neg z := hK_neg_diff z (by linarith [hR.2.1]) (by linarith [hR.2.2])
        exact ((hd_log.neg.mul hd_exp).mul hd_K).differentiableWithinAt)
      (by
        intro p hp
        obtain ⟨hξ, h1, h2⟩ := (hmem_Z2 p).mp hp
        have hK : ContinuousAt K_neg p := (hK_neg_diff p (by linarith) (by linarith)).continuousAt
        simpa [r2, fn, g] using residue_gv_at_rho hξ hK t)
    rw [hRes]
    have hfib : ∑ i ∈ I_neg, Complex.exp (riemannXiZeros i * (t : ℂ)) * K_neg (riemannXiZeros i) =
        ∑ p ∈ Z2, ∑ _i ∈ I_neg.filter (fun i => riemannXiZeros i = p),
          Complex.exp (p * (t : ℂ)) * K_neg p := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := riemannXiZeros) (t := Z2)
        (fun i hi => Finset.mem_image_of_mem _ hi)]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    rw [hfib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [r2, Finset.sum_const, nsmul_eq_mul, neg_mul]
    congr 2
    have hcard_eq : (I_neg.filter (fun i => riemannXiZeros i = p)).card =
        (MeromorphicOn.divisor riemannXi ⊤ p).toNat := by
      rw [← ncard_setOf_riemannXiZeros_eq p]
      have hfin_p := finite_setOf_riemannXiZeros_eq p
      rw [Set.ncard_eq_toFinset_card _ hfin_p]
      congr 1; ext i
      simp only [Finset.mem_filter, hmem_Ineg, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨fun h => h.2, fun heq => ⟨by rw [heq]; exact ((hmem_Z2 p).mp hp).2, heq⟩⟩
    exact_mod_cast hcard_eq.symm
  -- 3. Rectangle 3: `[-3/2, σ] × [-y₀, y₀]` for `fm`
  have hRect3 : Rectangle.boundaryIntegral fm (-(3 / 2 : ℝ)) σ (-y₀) y₀ =
      (x : ℂ) * A 1 - logDeriv riemannZeta 0 -
        ∑ i ∈ I_mid, Complex.exp (riemannXiZeros i * (t : ℂ)) * A (riemannXiZeros i) := by
    set Z3 : Finset ℂ := I_mid.image riemannXiZeros
    have hmem_Z3 : ∀ z : ℂ, z ∈ Z3 ↔ riemannXi z = 0 ∧ -y₀ < z.im ∧ z.im < y₀ := by
      intro z; simp only [Z3, Finset.mem_image, hmem_Imid]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨riemannXiZeros_eq_zero i, hi⟩
      · rintro ⟨hξ, hi⟩
        obtain ⟨hord, hsupp⟩ := riemannXi_mem_support_of_zero hξ
        exact ⟨⟨⟨z, hsupp⟩, ⟨0, hord⟩⟩, hi, rfl⟩
    set S3 : Finset ℂ := insert 1 (insert 0 Z3)
    have h1_not_Z3 : (1 : ℂ) ∉ Z3 := fun h => by
      have := ((hmem_Z3 1).mp h).1; rw [riemannXi_one] at this; norm_num at this
    have h0_not_Z3 : (0 : ℂ) ∉ Z3 := fun h => by
      have := ((hmem_Z3 0).mp h).1; rw [riemannXi_zero] at this; norm_num at this
    let r3 : ℂ → ℂ := fun p =>
      if p = 1 then (x : ℂ) * A 1
      else if p = 0 then -logDeriv riemannZeta 0
      else -(((MeromorphicOn.divisor riemannXi ⊤ p).toNat : ℂ)) * (Complex.exp (p * (t : ℂ)) * A p)
    have hRes := Rectangle.residues (f := fm) (a := -(3 / 2 : ℝ)) (b := σ) (c := -y₀) (d := y₀)
      (s := S3) (r := r3)
      (by
        intro p hp
        simp only [S3, Finset.mem_insert] at hp
        rcases hp with rfl | rfl | hpZ
        · exact Complex.mem_reProdIm.mpr ⟨⟨by simp; norm_num, by simp; exact hσ1⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
        · exact Complex.mem_reProdIm.mpr ⟨⟨by simp, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
        · obtain ⟨hξ, h1, h2⟩ := (hmem_Z3 p).mp hpZ
          have ⟨hre0, hre1⟩ := riemannXi_re_mem_Ioo_of_eq_zero hξ
          exact Complex.mem_reProdIm.mpr ⟨⟨by linarith, by linarith⟩, ⟨h1, h2⟩⟩)
      (by
        intro z ⟨hzR, hzS⟩
        simp only [S3, Finset.mem_coe, Finset.mem_insert, not_or] at hzS
        obtain ⟨hz1, hz0, hzZ⟩ := hzS
        have hR := Complex.mem_reProdIm.mp hzR
        rw [Set.uIcc_of_le (by linarith : -(3 / 2 : ℝ) ≤ σ), Set.uIcc_of_le (by linarith : -y₀ ≤ y₀)] at hR
        have hζne : riemannZeta z ≠ 0 := by
          intro hζ0
          by_cases him0 : z.im = 0
          · rcases lt_trichotomy z.re 0 with hlt | heq | hgt
            · exact riemannZeta_ne_zero_of_re_mem_neg_three_halves_zero' hR.1.1 hlt him0 hζ0
            · exact hz0 (Complex.ext heq him0)
            · by_cases hre1 : z.re < 1
              · exact riemannXi_ne_zero_of_im_eq_zero him0 ((riemannXi_eq_zero_iff hgt hre1).mpr hζ0)
              · exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hre1) hζ0
          · have ⟨hre0, hre1⟩ := riemannZeta_re_mem_Ioo_of_eq_zero_of_im_ne_zero hζ0 him0
            have hξ0 : riemannXi z = 0 := (riemannXi_eq_zero_iff hre0 hre1).mpr hζ0
            obtain ⟨hord, hsupp⟩ := riemannXi_mem_support_of_zero hξ0
            have him_lt : |z.im| < y₀ := lt_of_le_of_ne (abs_le.mpr hR.2) fun heq =>
              hy₀_ne ⟨⟨z, hsupp⟩, ⟨0, hord⟩⟩ heq
            exact hzZ ((hmem_Z3 z).mpr ⟨hξ0, abs_lt.mp him_lt⟩)
        have hOpen : DifferentiableOn ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
          fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
        have hAnζ := hOpen.analyticAt (isOpen_compl_singleton.mem_nhds hz1)
        have hd_log : DifferentiableAt ℂ (logDeriv riemannZeta) z :=
          (hAnζ.deriv.div hAnζ hζne).differentiableAt
        have hd_exp : DifferentiableAt ℂ (fun s : ℂ => Complex.exp (s * (t : ℂ))) z := by fun_prop
        have hd_A : DifferentiableAt ℂ A z := hA_diff z (lt_of_le_of_lt (abs_le.mpr hR.2) (by linarith)) hz0
        exact ((hd_log.neg.mul hd_exp).mul hd_A).differentiableWithinAt)
      (by
        intro p hp
        simp only [S3, Finset.mem_insert] at hp
        rcases hp with rfl | rfl | hpZ
        · have hA1 : ContinuousAt A 1 := (hA_diff 1 (by simp; linarith) one_ne_zero).continuousAt
          have hr := residue_gv_at_one hA1 t
          rw [hexp_t] at hr
          simpa [r3, fm, g] using hr
        · simpa [r3, fm, g] using residue_gv_at_zero hA_res0 t
        · have hp1 : p ≠ 1 := fun h => h1_not_Z3 (h ▸ hpZ)
          have hp0 : p ≠ 0 := fun h => h0_not_Z3 (h ▸ hpZ)
          obtain ⟨hξ, h1, h2⟩ := (hmem_Z3 p).mp hpZ
          have hAp : ContinuousAt A p :=
            (hA_diff p (lt_of_lt_of_le (abs_lt.mpr ⟨h1, h2⟩) (by linarith)) hp0).continuousAt
          simpa [r3, fm, g, hp1, hp0] using residue_gv_at_rho hξ hAp t)
    rw [hRes]
    have h1_not_ins : (1 : ℂ) ∉ insert (0 : ℂ) Z3 := by simp [h1_not_Z3]
    rw [Finset.sum_insert h1_not_ins, Finset.sum_insert h0_not_Z3]
    simp only [r3, ↓reduceIte, show (0 : ℂ) ≠ 1 by norm_num]
    have hZ_sum : ∑ p ∈ Z3,
          (if p = 1 then (x : ℂ) * A 1 else if p = 0 then -logDeriv riemannZeta 0
           else -(((MeromorphicOn.divisor riemannXi ⊤ p).toNat : ℂ)) * (Complex.exp (p * (t : ℂ)) * A p)) =
        -(∑ i ∈ I_mid, Complex.exp (riemannXiZeros i * (t : ℂ)) * A (riemannXiZeros i)) := by
      have hfib : ∑ i ∈ I_mid, Complex.exp (riemannXiZeros i * (t : ℂ)) * A (riemannXiZeros i) =
          ∑ p ∈ Z3, ∑ _i ∈ I_mid.filter (fun i => riemannXiZeros i = p),
            Complex.exp (p * (t : ℂ)) * A p := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := riemannXiZeros) (t := Z3)
          (fun i hi => Finset.mem_image_of_mem _ hi)]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i hi => ?_
        rw [(Finset.mem_filter.mp hi).2]
      rw [hfib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp1 : p ≠ 1 := fun h => h1_not_Z3 (h ▸ hp)
      have hp0 : p ≠ 0 := fun h => h0_not_Z3 (h ▸ hp)
      simp only [hp1, hp0, ↓reduceIte, Finset.sum_const, nsmul_eq_mul, neg_mul]
      congr 2
      have hcard_eq : (I_mid.filter (fun i => riemannXiZeros i = p)).card =
          (MeromorphicOn.divisor riemannXi ⊤ p).toNat := by
        rw [← ncard_setOf_riemannXiZeros_eq p]
        have hfin_p := finite_setOf_riemannXiZeros_eq p
        rw [Set.ncard_eq_toFinset_card _ hfin_p]
        congr 1; ext i
        simp only [Finset.mem_filter, hmem_Imid, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨fun h => h.2, fun heq => ⟨by rw [heq]; exact ((hmem_Z3 p).mp hp).2, heq⟩⟩
      exact_mod_cast hcard_eq.symm
    rw [hZ_sum]; ring
  -- 4. Continuity on `Re = σ` and on horizontal lines `Im = ±y₀` for exact edge algebra
  have hCont_g_sigma : Continuous (fun y : ℝ => g ((σ : ℂ) + (y : ℂ) * I)) := by
    have hL : Continuous (fun y : ℝ => -logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)) := by
      refine continuous_iff_continuousAt.mpr fun y => ?_
      have h1 : (σ : ℂ) + (y : ℂ) * I ≠ 1 := fun h => by
        have := congrArg Complex.re h; simp at this; linarith
      have hOpen : DifferentiableOn ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
        fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
      have hAn := hOpen.analyticAt (isOpen_compl_singleton.mem_nhds h1)
      have hne0 := riemannZeta_ne_zero_of_one_lt_re (s := (σ : ℂ) + (y : ℂ) * I) (by simpa using hσ1)
      exact ContinuousAt.comp (f := fun w : ℝ => (σ : ℂ) + (w : ℂ) * I)
        (g := fun z => -logDeriv riemannZeta z) (hAn.deriv.div hAn hne0).continuousAt.neg (by fun_prop)
    exact hL.mul (by fun_prop)
  have hCont_fp_sigma : Continuous (fun y : ℝ => fp (Rectangle.xy σ y)) := by
    have h1 : Continuous (fun y : ℝ => K_pos ((σ : ℂ) + (y : ℂ) * I)) := by
      have heq : (fun y : ℝ => K_pos ((σ : ℂ) + (y : ℂ) * I)) =
          fun y : ℝ => A ((σ : ℂ) + (y : ℂ) * I) + B ((σ : ℂ) + (y : ℂ) * I) := by
        ext y; exact hK_pos _
      rw [heq]; exact hA_cont_sigma.add hB_cont_sigma
    exact hCont_g_sigma.mul h1
  have hCont_fn_sigma : Continuous (fun y : ℝ => fn (Rectangle.xy σ y)) := by
    have h1 : Continuous (fun y : ℝ => K_neg ((σ : ℂ) + (y : ℂ) * I)) := by
      have heq : (fun y : ℝ => K_neg ((σ : ℂ) + (y : ℂ) * I)) =
          fun y : ℝ => A ((σ : ℂ) + (y : ℂ) * I) - B ((σ : ℂ) + (y : ℂ) * I) := by
        ext y; exact hK_neg _
      rw [heq]; exact hA_cont_sigma.sub hB_cont_sigma
    exact hCont_g_sigma.mul h1
  have hCont_fm_sigma : Continuous (fun y : ℝ => fm (Rectangle.xy σ y)) :=
    hCont_g_sigma.mul hA_cont_sigma
  have hCont_fB_sigma : Continuous (fun y : ℝ => fB (Rectangle.xy σ y)) :=
    hCont_g_sigma.mul hB_cont_sigma
  -- Right vertical edge identity:
  -- `V_right - (V_rect1 + V_rect2 + V_rect3) = V_top_tail + V_bot_tail + V_B_pos - V_B_neg`
  set V_right : ℂ :=
    Rectangle.verticalEdge fn σ (-H) 0 + Rectangle.verticalEdge fp σ 0 H
  have hV_right_eq : V_right =
      (∫ y in (-H)..0, (-logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)) *
          Complex.exp (((σ : ℂ) + (y : ℂ) * I) * (Real.log x : ℂ)) *
          K_neg ((σ : ℂ) + (y : ℂ) * I)) / (2 * (Real.pi : ℂ)) +
      (∫ y in (0 : ℝ)..H, (-logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)) *
          Complex.exp (((σ : ℂ) + (y : ℂ) * I) * (Real.log x : ℂ)) *
          K_pos ((σ : ℂ) + (y : ℂ) * I)) / (2 * (Real.pi : ℂ)) := rfl
  have hRight_diff :
      V_right -
        (Rectangle.verticalEdge fp σ y₀ H' + Rectangle.verticalEdge fn σ (-H') (-y₀) +
          Rectangle.verticalEdge fm σ (-y₀) y₀) =
      Rectangle.verticalEdge fp σ H' H + Rectangle.verticalEdge fn σ (-H) (-H') +
        Rectangle.verticalEdge fB σ 0 y₀ - Rectangle.verticalEdge fB σ (-y₀) 0 := by
    have h1 : Rectangle.verticalEdge fp σ 0 H =
        Rectangle.verticalEdge fp σ 0 y₀ + Rectangle.verticalEdge fp σ y₀ H' +
          Rectangle.verticalEdge fp σ H' H := by
      unfold Rectangle.verticalEdge
      rw [← add_div, ← add_div,
        intervalIntegral.integral_add_adjacent_intervals (hCont_fp_sigma.intervalIntegrable _ _)
          (hCont_fp_sigma.intervalIntegrable _ _),
        intervalIntegral.integral_add_adjacent_intervals (hCont_fp_sigma.intervalIntegrable _ _)
          (hCont_fp_sigma.intervalIntegrable _ _)]
    have h2 : Rectangle.verticalEdge fn σ (-H) 0 =
        Rectangle.verticalEdge fn σ (-H) (-H') + Rectangle.verticalEdge fn σ (-H') (-y₀) +
          Rectangle.verticalEdge fn σ (-y₀) 0 := by
      unfold Rectangle.verticalEdge
      rw [← add_div, ← add_div,
        intervalIntegral.integral_add_adjacent_intervals (hCont_fn_sigma.intervalIntegrable _ _)
          (hCont_fn_sigma.intervalIntegrable _ _),
        intervalIntegral.integral_add_adjacent_intervals (hCont_fn_sigma.intervalIntegrable _ _)
          (hCont_fn_sigma.intervalIntegrable _ _)]
    have h3 : Rectangle.verticalEdge fm σ (-y₀) y₀ =
        Rectangle.verticalEdge fm σ (-y₀) 0 + Rectangle.verticalEdge fm σ 0 y₀ := by
      unfold Rectangle.verticalEdge
      rw [← add_div,
        intervalIntegral.integral_add_adjacent_intervals (hCont_fm_sigma.intervalIntegrable _ _)
          (hCont_fm_sigma.intervalIntegrable _ _)]
    have h4 : Rectangle.verticalEdge fp σ 0 y₀ - Rectangle.verticalEdge fm σ 0 y₀ =
        Rectangle.verticalEdge fB σ 0 y₀ := by
      unfold Rectangle.verticalEdge
      rw [← sub_div, ← intervalIntegral.integral_sub (hCont_fp_sigma.intervalIntegrable _ _)
        (hCont_fm_sigma.intervalIntegrable _ _)]
      congr 1; refine intervalIntegral.integral_congr fun y _ => ?_
      dsimp only [fp, fm, fB]; rw [hK_pos]; ring
    have h5 : Rectangle.verticalEdge fn σ (-y₀) 0 - Rectangle.verticalEdge fm σ (-y₀) 0 =
        -Rectangle.verticalEdge fB σ (-y₀) 0 := by
      unfold Rectangle.verticalEdge
      rw [← sub_div, ← neg_div, ← intervalIntegral.integral_neg,
        ← intervalIntegral.integral_sub (hCont_fn_sigma.intervalIntegrable _ _)
          (hCont_fm_sigma.intervalIntegrable _ _)]
      congr 1; refine intervalIntegral.integral_congr fun y _ => ?_
      dsimp only [fn, fm, fB]; rw [hK_neg]; ring
    dsimp only [V_right]
    rw [h1, h2, h3]
    linear_combination h4 + h5
  -- Horizontal edge cancellation at `±y₀`
  have hxy_cont : ∀ v : ℝ, Continuous (fun w : ℝ => Rectangle.xy w v) := fun v => by
    unfold Rectangle.xy; fun_prop
  have hCont_hor : ∀ (v : ℝ), |v| = y₀ →
      ContinuousOn (fun u : ℝ => g (Rectangle.xy u v)) (Set.Icc (-(3 / 2 : ℝ)) σ) := fun v hv => by
    intro u hu
    have hv_ne0 : v ≠ 0 := fun h => by rw [h, abs_zero] at hv; linarith
    have hz1 : Rectangle.xy u v ≠ 1 := fun h => by
      have := congrArg Complex.im h; simp [Rectangle.xy] at this; exact hv_ne0 this
    have hζne : riemannZeta (Rectangle.xy u v) ≠ 0 := by
      intro hζ0
      have ⟨hre0, hre1⟩ := riemannZeta_re_mem_Ioo_of_eq_zero_of_im_ne_zero hζ0 (by simpa [Rectangle.xy] using hv_ne0)
      have hξ0 : riemannXi (Rectangle.xy u v) = 0 := (riemannXi_eq_zero_iff hre0 hre1).mpr hζ0
      obtain ⟨hord, hsupp⟩ := riemannXi_mem_support_of_zero hξ0
      exact hy₀_ne ⟨⟨Rectangle.xy u v, hsupp⟩, ⟨0, hord⟩⟩
        (by show |(Rectangle.xy u v).im| = y₀; simpa [Rectangle.xy] using hv)
    have hOpen : DifferentiableOn ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
      fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
    have hAn := hOpen.analyticAt (isOpen_compl_singleton.mem_nhds hz1)
    have hc_g : ContinuousAt g (Rectangle.xy u v) :=
      (hAn.deriv.div hAn hζne).continuousAt.neg.mul
        (by fun_prop : Continuous fun s : ℂ => Complex.exp (s * (t : ℂ))).continuousAt
    exact (ContinuousAt.comp (f := fun w : ℝ => Rectangle.xy w v) hc_g (hxy_cont v).continuousAt).continuousWithinAt
  have hHor_y0_pos :
      Rectangle.horizontalEdge fp y₀ (-(3 / 2 : ℝ)) σ -
        Rectangle.horizontalEdge fm y₀ (-(3 / 2 : ℝ)) σ =
      Rectangle.horizontalEdge fB y₀ (-(3 / 2 : ℝ)) σ := by
    unfold Rectangle.horizontalEdge
    have hcg := hCont_hor y₀ (abs_of_pos (by linarith))
    have hcKp : ContinuousOn (fun u : ℝ => K_pos (Rectangle.xy u y₀)) (Set.Icc (-(3 / 2 : ℝ)) σ) := fun u _ =>
      (ContinuousAt.comp (f := fun w : ℝ => Rectangle.xy w y₀)
        (hK_pos_diff _ (by simp [Rectangle.xy]; linarith) (by simp [Rectangle.xy]; linarith)).continuousAt
        (hxy_cont y₀).continuousAt).continuousWithinAt
    have hcA : ContinuousOn (fun u : ℝ => A (Rectangle.xy u y₀)) (Set.Icc (-(3 / 2 : ℝ)) σ) := fun u _ =>
      (ContinuousAt.comp (f := fun w : ℝ => Rectangle.xy w y₀)
        (hA_diff _ (by simp [Rectangle.xy, abs_of_pos (by linarith : 0 < y₀)]; linarith)
          (fun h => by have := congrArg Complex.im h; simp [Rectangle.xy] at this; linarith)).continuousAt
        (hxy_cont y₀).continuousAt).continuousWithinAt
    have hi1 : IntervalIntegrable (fun u : ℝ => fp (Rectangle.xy u y₀)) volume (-(3 / 2 : ℝ)) σ :=
      (hcg.mul hcKp).intervalIntegrable_of_Icc (by linarith)
    have hi2 : IntervalIntegrable (fun u : ℝ => fm (Rectangle.xy u y₀)) volume (-(3 / 2 : ℝ)) σ :=
      (hcg.mul hcA).intervalIntegrable_of_Icc (by linarith)
    rw [← sub_div, ← intervalIntegral.integral_sub hi1 hi2]
    congr 1; refine intervalIntegral.integral_congr fun u _ => ?_
    dsimp only [fp, fm, fB]; rw [hK_pos]; ring
  have hHor_y0_neg :
      Rectangle.horizontalEdge fm (-y₀) (-(3 / 2 : ℝ)) σ -
        Rectangle.horizontalEdge fn (-y₀) (-(3 / 2 : ℝ)) σ =
      Rectangle.horizontalEdge fB (-y₀) (-(3 / 2 : ℝ)) σ := by
    unfold Rectangle.horizontalEdge
    have hcg := hCont_hor (-y₀) (by rw [abs_neg, abs_of_pos (by linarith)])
    have hcKn : ContinuousOn (fun u : ℝ => K_neg (Rectangle.xy u (-y₀))) (Set.Icc (-(3 / 2 : ℝ)) σ) := fun u _ =>
      (ContinuousAt.comp (f := fun w : ℝ => Rectangle.xy w (-y₀))
        (hK_neg_diff _ (by simp [Rectangle.xy]; linarith) (by simp [Rectangle.xy]; linarith)).continuousAt
        (hxy_cont (-y₀)).continuousAt).continuousWithinAt
    have hcA : ContinuousOn (fun u : ℝ => A (Rectangle.xy u (-y₀))) (Set.Icc (-(3 / 2 : ℝ)) σ) := fun u _ =>
      (ContinuousAt.comp (f := fun w : ℝ => Rectangle.xy w (-y₀))
        (hA_diff _ (by simp [Rectangle.xy, abs_of_pos (by linarith : 0 < y₀)]; linarith)
          (fun h => by have := congrArg Complex.im h; simp [Rectangle.xy] at this; linarith)).continuousAt
        (hxy_cont (-y₀)).continuousAt).continuousWithinAt
    have hi1 : IntervalIntegrable (fun u : ℝ => fm (Rectangle.xy u (-y₀))) volume (-(3 / 2 : ℝ)) σ :=
      (hcg.mul hcA).intervalIntegrable_of_Icc (by linarith)
    have hi2 : IntervalIntegrable (fun u : ℝ => fn (Rectangle.xy u (-y₀))) volume (-(3 / 2 : ℝ)) σ :=
      (hcg.mul hcKn).intervalIntegrable_of_Icc (by linarith)
    rw [← sub_div, ← intervalIntegral.integral_sub hi1 hi2]
    congr 1; refine intervalIntegral.integral_congr fun u _ => ?_
    dsimp only [fn, fm, fB]; rw [hK_neg]; ring
  -- 5. Partition `zerosUpTo H` into `I_pos ∪ I_neg ∪ I_mid ∪ I_top`
  set I_top : Finset RiemannXiZerosIndex :=
    (zerosUpTo H).filter (fun i => H' < |(riemannXiZeros i).im|)
  let Z_term : RiemannXiZerosIndex → ℂ := fun i =>
    Complex.exp (riemannXiZeros i * (t : ℂ)) *
      (if 0 < (riemannXiZeros i).im then K_pos (riemannXiZeros i) else K_neg (riemannXiZeros i))
  have hDisj_pn : Disjoint I_pos I_neg := Finset.disjoint_left.mpr fun i h1 h2 => by
    linarith [(hmem_Ipos i).mp h1, (hmem_Ineg i).mp h2]
  have hDisj_pnm : Disjoint (I_pos ∪ I_neg) I_mid := Finset.disjoint_left.mpr fun i h1 h2 => by
    rcases Finset.mem_union.mp h1 with hp | hn
    · linarith [(hmem_Ipos i).mp hp, (hmem_Imid i).mp h2]
    · linarith [(hmem_Ineg i).mp hn, (hmem_Imid i).mp h2]
  have hDisj_all : Disjoint (I_pos ∪ I_neg ∪ I_mid) I_top := Finset.disjoint_left.mpr fun i h1 h2 => by
    have hgt : H' < |(riemannXiZeros i).im| := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with hpn | hm
    · rcases Finset.mem_union.mp hpn with hp | hn
      · have h := (hmem_Ipos i).mp hp
        rw [abs_of_pos (by linarith)] at hgt; linarith
      · have h := (hmem_Ineg i).mp hn
        rw [abs_of_neg (by linarith)] at hgt; linarith
    · have h := (hmem_Imid i).mp hm
      have : |(riemannXiZeros i).im| < y₀ := abs_lt.mpr h
      linarith
  have hZero_part : zerosUpTo H = I_pos ∪ I_neg ∪ I_mid ∪ I_top := by
    ext i
    simp only [I_top, Finset.mem_union, Finset.mem_filter, mem_zerosUpTo, hmem_Ipos, hmem_Ineg, hmem_Imid]
    constructor
    · intro hle
      by_cases hgt : H' < |(riemannXiZeros i).im|
      · exact Or.inr ⟨hle, hgt⟩
      · have hltH' : |(riemannXiZeros i).im| < H' := lt_of_le_of_ne (not_lt.mp hgt) (hH'_ne i)
        by_cases hlt_y0 : |(riemannXiZeros i).im| < y₀
        · exact Or.inl (Or.inr (abs_lt.mp hlt_y0))
        · have hgt_y0 : y₀ < |(riemannXiZeros i).im| :=
            lt_of_le_of_ne (not_lt.mp hlt_y0) (hy₀_ne i).symm
          rcases lt_or_gt_of_ne (riemannXiZeros_im_ne_zero i) with hneg | hpos
          · rw [abs_of_neg hneg] at hgt_y0 hltH'
            exact Or.inl (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
          · rw [abs_of_pos hpos] at hgt_y0 hltH'
            exact Or.inl (Or.inl (Or.inl ⟨hgt_y0, hltH'⟩))
    · rintro (((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨hle, _⟩)
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
      · exact (abs_lt.mpr ⟨h1, h2⟩).le.trans (by linarith)
      · exact hle
  have hZero_sum_diff :
      (∑ i ∈ zerosUpTo H, Z_term i) -
        ((∑ i ∈ I_pos, Complex.exp (riemannXiZeros i * (t : ℂ)) * K_pos (riemannXiZeros i)) +
         (∑ i ∈ I_neg, Complex.exp (riemannXiZeros i * (t : ℂ)) * K_neg (riemannXiZeros i)) +
         (∑ i ∈ I_mid, Complex.exp (riemannXiZeros i * (t : ℂ)) * A (riemannXiZeros i))) =
      (∑ i ∈ I_mid, Complex.exp (riemannXiZeros i * (t : ℂ)) *
        (if 0 < (riemannXiZeros i).im then B (riemannXiZeros i) else -B (riemannXiZeros i))) +
      (∑ i ∈ I_top, Z_term i) := by
    rw [hZero_part, Finset.sum_union hDisj_all, Finset.sum_union hDisj_pnm, Finset.sum_union hDisj_pn]
    have hSp : ∑ i ∈ I_pos, Z_term i =
        ∑ i ∈ I_pos, Complex.exp (riemannXiZeros i * (t : ℂ)) * K_pos (riemannXiZeros i) :=
      Finset.sum_congr rfl fun i hi => by
        dsimp only [Z_term]; rw [if_pos (by linarith [(hmem_Ipos i).mp hi])]
    have hSn : ∑ i ∈ I_neg, Z_term i =
        ∑ i ∈ I_neg, Complex.exp (riemannXiZeros i * (t : ℂ)) * K_neg (riemannXiZeros i) :=
      Finset.sum_congr rfl fun i hi => by
        dsimp only [Z_term]; rw [if_neg (not_lt.mpr (by linarith [(hmem_Ineg i).mp hi]))]
    have hSm : (∑ i ∈ I_mid, Z_term i) -
        (∑ i ∈ I_mid, Complex.exp (riemannXiZeros i * (t : ℂ)) * A (riemannXiZeros i)) =
        ∑ i ∈ I_mid, Complex.exp (riemannXiZeros i * (t : ℂ)) *
          (if 0 < (riemannXiZeros i).im then B (riemannXiZeros i) else -B (riemannXiZeros i)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [Z_term]
      split_ifs
      · rw [hK_pos]; ring
      · rw [hK_neg]; ring
    rw [hSp, hSn]; linear_combination hSm
  -- 6. Master exact algebraic identity combining all 3 rectangles!
  have hMaster_eq :
      V_right - (x : ℂ) * A 1 + ∑ i ∈ zerosUpTo H, Z_term i =
      (-logDeriv riemannZeta 0) +
      (Rectangle.verticalEdge fp σ H' H + Rectangle.verticalEdge fn σ (-H) (-H')) +
      (Rectangle.verticalEdge fB σ 0 y₀ - Rectangle.verticalEdge fB σ (-y₀) 0) +
      (-Rectangle.horizontalEdge fB y₀ (-(3 / 2 : ℝ)) σ -
        Rectangle.horizontalEdge fB (-y₀) (-(3 / 2 : ℝ)) σ) +
      (Rectangle.horizontalEdge fp H' (-(3 / 2 : ℝ)) σ -
        Rectangle.horizontalEdge fn (-H') (-(3 / 2 : ℝ)) σ) +
      (Rectangle.verticalEdge fp (-(3 / 2 : ℝ)) y₀ H' +
        Rectangle.verticalEdge fn (-(3 / 2 : ℝ)) (-H') (-y₀) +
        Rectangle.verticalEdge fm (-(3 / 2 : ℝ)) (-y₀) y₀) +
      (∑ i ∈ I_mid, Complex.exp (riemannXiZeros i * (t : ℂ)) *
        (if 0 < (riemannXiZeros i).im then B (riemannXiZeros i) else -B (riemannXiZeros i))) +
      (∑ i ∈ I_top, Z_term i) := by
    have hSumR := congrArg₂ (· + ·) (congrArg₂ (· + ·) hRect1 hRect2) hRect3
    simp only [Rectangle.boundaryIntegral] at hSumR
    linear_combination hRight_diff + hZero_sum_diff - hHor_y0_pos - hHor_y0_neg + hSumR
  -- 7. Bound each of the 8 error pieces explicitly!
  have h2pi_norm : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have h2piI_norm : ‖(2 * (Real.pi : ℂ) * I)‖ = 2 * Real.pi := by
    rw [norm_mul, h2pi_norm, Complex.norm_I, mul_one]
  -- Piece 1: `‖-logDeriv ζ 0‖ ≤ 2`
  have hB1 : ‖-logDeriv riemannZeta 0‖ ≤ 2 := by
    rw [norm_neg]; exact norm_logDeriv_riemannZeta_zero_le
  -- Piece 2: Right tails `[H', H]` and `[-H, -H']`
  have hB2 : ‖Rectangle.verticalEdge fp σ H' H + Rectangle.verticalEdge fn σ (-H) (-H')‖ ≤
      110 * (x ^ σ / H ^ 2) * (1 / (σ - 1) + 8) := by
    have hp_le : ‖Rectangle.verticalEdge fp σ H' H‖ ≤
        (1 / (2 * Real.pi)) * ((1 / (σ - 1) + 8) * x ^ σ * (320 / H ^ 2)) := by
      rw [Rectangle.verticalEdge, norm_div, h2pi_norm]
      have hint : ‖∫ y in H'..H, fp (Rectangle.xy σ y)‖ ≤
          ((1 / (σ - 1) + 8) * x ^ σ * (320 / H ^ 2)) * |H - H'| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
        rw [Set.uIoc_of_le hH'_lt_H.le] at hy
        dsimp only [fp, g, Rectangle.xy]
        rw [norm_mul, norm_mul, norm_neg, hexp_re]
        have hL := norm_logDeriv_riemannZeta_sigma_le hσ1 hσ2 y
        have hK := hTop_small ((σ : ℂ) + (y : ℂ) * I) (by simp; linarith) (by simp; exact hσ2)
          (by simp; linarith [hy.1]) (by simp; exact hy.2) (fun h => by
            have := congrArg Complex.re h; simp at this; linarith)
        exact mul_le_mul (mul_le_mul_of_nonneg_right hL (Real.rpow_pos_of_pos hxPos _).le) hK
          (norm_nonneg _) (by positivity)
      have hlen : |H - H'| ≤ 1 := by rw [abs_of_pos (by linarith)]; linarith
      calc ‖∫ y in H'..H, fp (Rectangle.xy σ y)‖ / (2 * Real.pi)
          ≤ (((1 / (σ - 1) + 8) * x ^ σ * (320 / H ^ 2)) * |H - H'|) / (2 * Real.pi) :=
            div_le_div_of_nonneg_right hint (by positivity)
        _ ≤ (((1 / (σ - 1) + 8) * x ^ σ * (320 / H ^ 2)) * 1) / (2 * Real.pi) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlen (by positivity)) (by positivity)
        _ = (1 / (2 * Real.pi)) * ((1 / (σ - 1) + 8) * x ^ σ * (320 / H ^ 2)) := by ring
    have hn_le : ‖Rectangle.verticalEdge fn σ (-H) (-H')‖ ≤
        (1 / (2 * Real.pi)) * ((1 / (σ - 1) + 8) * x ^ σ * (320 / H ^ 2)) := by
      rw [Rectangle.verticalEdge, norm_div, h2pi_norm]
      have hint : ‖∫ y in (-H)..(-H'), fn (Rectangle.xy σ y)‖ ≤
          ((1 / (σ - 1) + 8) * x ^ σ * (320 / H ^ 2)) * |-H' - -H| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
        rw [Set.uIoc_of_le (by linarith : -H ≤ -H')] at hy
        dsimp only [fn, g, Rectangle.xy]
        rw [norm_mul, norm_mul, norm_neg, hexp_re]
        have hL := norm_logDeriv_riemannZeta_sigma_le hσ1 hσ2 y
        have hK := hBot_small ((σ : ℂ) + (y : ℂ) * I) (by simp; linarith) (by simp; exact hσ2)
          (by simp; linarith [hy.1]) (by simp; linarith [hy.2]) (fun h => by
            have := congrArg Complex.re h; simp at this; linarith)
        exact mul_le_mul (mul_le_mul_of_nonneg_right hL (Real.rpow_pos_of_pos hxPos _).le) hK
          (norm_nonneg _) (by positivity)
      have hlen : |-H' - -H| ≤ 1 := by rw [show -H' - -H = H - H' by ring, abs_of_pos (by linarith)]; linarith
      calc ‖∫ y in (-H)..(-H'), fn (Rectangle.xy σ y)‖ / (2 * Real.pi)
          ≤ (((1 / (σ - 1) + 8) * x ^ σ * (320 / H ^ 2)) * |-H' - -H|) / (2 * Real.pi) :=
            div_le_div_of_nonneg_right hint (by positivity)
        _ ≤ (((1 / (σ - 1) + 8) * x ^ σ * (320 / H ^ 2)) * 1) / (2 * Real.pi) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlen (by positivity)) (by positivity)
        _ = (1 / (2 * Real.pi)) * ((1 / (σ - 1) + 8) * x ^ σ * (320 / H ^ 2)) := by ring
    have hcoeff : 2 * (1 / (2 * Real.pi)) * 320 ≤ 110 := by
      have : 2 * (1 / (2 * Real.pi)) * 320 = 320 / Real.pi := by field_simp [Real.pi_ne_zero]
      rw [this, div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
    have hnn : 0 ≤ (x ^ σ / H ^ 2) * (1 / (σ - 1) + 8) := by
      have : 0 < 1 / (σ - 1) := one_div_pos.mpr (by linarith)
      positivity
    calc ‖Rectangle.verticalEdge fp σ H' H + Rectangle.verticalEdge fn σ (-H) (-H')‖
        ≤ ‖Rectangle.verticalEdge fp σ H' H‖ + ‖Rectangle.verticalEdge fn σ (-H) (-H')‖ := norm_add_le _ _
      _ ≤ (1 / (2 * Real.pi)) * ((1 / (σ - 1) + 8) * x ^ σ * (320 / H ^ 2)) +
          (1 / (2 * Real.pi)) * ((1 / (σ - 1) + 8) * x ^ σ * (320 / H ^ 2)) := add_le_add hp_le hn_le
      _ = (2 * (1 / (2 * Real.pi)) * 320) * ((x ^ σ / H ^ 2) * (1 / (σ - 1) + 8)) := by ring
      _ ≤ 110 * ((x ^ σ / H ^ 2) * (1 / (σ - 1) + 8)) := mul_le_mul_of_nonneg_right hcoeff hnn
      _ = 110 * (x ^ σ / H ^ 2) * (1 / (σ - 1) + 8) := by ring
  -- Piece 3: Right middle `[0, y₀]` and `[-y₀, 0]` of `fB`
  have hB3 : ‖Rectangle.verticalEdge fB σ 0 y₀ - Rectangle.verticalEdge fB σ (-y₀) 0‖ ≤
      500 * (x ^ σ / H ^ 2) * (1 / (σ - 1) + 8) := by
    have hseg : ∀ (c d : ℝ), c ≤ d → -y₀ ≤ c → d ≤ y₀ → d - c ≤ 3 →
        ‖Rectangle.verticalEdge fB σ c d‖ ≤
          (3 / (2 * Real.pi)) * ((1 / (σ - 1) + 8) * x ^ σ * (460 / H ^ 2)) := by
      intro c d hcd hc hd hlen
      rw [Rectangle.verticalEdge, norm_div, h2pi_norm]
      have hint : ‖∫ y in c..d, fB (Rectangle.xy σ y)‖ ≤
          ((1 / (σ - 1) + 8) * x ^ σ * (460 / H ^ 2)) * |d - c| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
        rw [Set.uIoc_of_le hcd] at hy
        dsimp only [fB, g, Rectangle.xy]
        rw [norm_mul, norm_mul, norm_neg, hexp_re]
        have hL := norm_logDeriv_riemannZeta_sigma_le hσ1 hσ2 y
        have hs6 : ‖(σ : ℂ) + (y : ℂ) * I‖ ≤ 6 := by
          calc ‖(σ : ℂ) + (y : ℂ) * I‖ ≤ |((σ : ℂ) + (y : ℂ) * I).re| + |((σ : ℂ) + (y : ℂ) * I).im| :=
                Complex.norm_le_abs_re_add_abs_im _
            _ = |σ| + |y| := by simp
            _ ≤ 2 + 3 := add_le_add (by rw [abs_of_pos (by linarith)]; exact hσ2)
                (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
            _ ≤ 6 := by norm_num
        exact mul_le_mul (mul_le_mul_of_nonneg_right hL (Real.rpow_pos_of_pos hxPos _).le)
          (hB_small _ hs6) (norm_nonneg _) (by positivity)
      have habs : |d - c| ≤ 3 := by rw [abs_of_nonneg (by linarith)]; exact hlen
      calc ‖∫ y in c..d, fB (Rectangle.xy σ y)‖ / (2 * Real.pi)
          ≤ (((1 / (σ - 1) + 8) * x ^ σ * (460 / H ^ 2)) * |d - c|) / (2 * Real.pi) :=
            div_le_div_of_nonneg_right hint (by positivity)
        _ ≤ (((1 / (σ - 1) + 8) * x ^ σ * (460 / H ^ 2)) * 3) / (2 * Real.pi) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left habs (by positivity)) (by positivity)
        _ = (3 / (2 * Real.pi)) * ((1 / (σ - 1) + 8) * x ^ σ * (460 / H ^ 2)) := by ring
    have hp := hseg 0 y₀ (by linarith) (by linarith) le_rfl (by linarith)
    have hn := hseg (-y₀) 0 (by linarith) le_rfl (by linarith) (by linarith)
    have hcoeff : 2 * (3 / (2 * Real.pi)) * 460 ≤ 500 := by
      have : 2 * (3 / (2 * Real.pi)) * 460 = 1380 / Real.pi := by field_simp [Real.pi_ne_zero]; ring
      rw [this, div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
    have hnn : 0 ≤ (x ^ σ / H ^ 2) * (1 / (σ - 1) + 8) := by
      have : 0 < 1 / (σ - 1) := one_div_pos.mpr (by linarith)
      positivity
    calc ‖Rectangle.verticalEdge fB σ 0 y₀ - Rectangle.verticalEdge fB σ (-y₀) 0‖
        ≤ ‖Rectangle.verticalEdge fB σ 0 y₀‖ + ‖Rectangle.verticalEdge fB σ (-y₀) 0‖ := norm_sub_le _ _
      _ ≤ (3 / (2 * Real.pi)) * ((1 / (σ - 1) + 8) * x ^ σ * (460 / H ^ 2)) +
          (3 / (2 * Real.pi)) * ((1 / (σ - 1) + 8) * x ^ σ * (460 / H ^ 2)) := add_le_add hp hn
      _ = (2 * (3 / (2 * Real.pi)) * 460) * ((x ^ σ / H ^ 2) * (1 / (σ - 1) + 8)) := by ring
      _ ≤ 500 * ((x ^ σ / H ^ 2) * (1 / (σ - 1) + 8)) := mul_le_mul_of_nonneg_right hcoeff hnn
      _ = 500 * (x ^ σ / H ^ 2) * (1 / (σ - 1) + 8) := by ring
  -- Exact horizontal exponential integral `∫_{-3/2}^σ x^u du ≤ x^σ / log x` (saves `~150×–260×`!)
  have ht_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hCont_xu : Continuous (fun u : ℝ => x ^ u) :=
    continuous_const.rpow continuous_id fun _ => Or.inl hxPos.ne'
  have hint_xu : ∫ u in (-(3 / 2 : ℝ))..σ, x ^ u ≤ x ^ σ / Real.log x := by
    have hEq : (fun u : ℝ => x ^ u) = fun u => Real.exp (Real.log x * u) := by
      ext u; exact Real.rpow_def_of_pos hxPos u
    have hderiv : ∀ u ∈ Set.uIcc (-(3 / 2 : ℝ)) σ,
        HasDerivAt (fun w : ℝ => Real.exp (Real.log x * w) / Real.log x) (Real.exp (Real.log x * u)) u := by
      intro u _
      have h1 : HasDerivAt (fun w : ℝ => Real.log x * w) (Real.log x) u := by
        simpa using (hasDerivAt_id u).const_mul (Real.log x)
      have h2 := (Real.hasDerivAt_exp (Real.log x * u)).comp u h1
      have h3 := h2.div_const (Real.log x)
      simpa [mul_div_cancel_right₀ _ ht_pos.ne'] using h3
    have hcont : Continuous (fun u : ℝ => Real.exp (Real.log x * u)) := by fun_prop
    rw [hEq, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have hneg : 0 ≤ Real.exp (Real.log x * (-(3 / 2 : ℝ))) / Real.log x := by positivity
    rw [← Real.rpow_def_of_pos hxPos σ]
    linarith
  -- Piece 4: Horizontal edges at `±y₀` of `fB`
  have hB4 : ‖-Rectangle.horizontalEdge fB y₀ (-(3 / 2 : ℝ)) σ -
      Rectangle.horizontalEdge fB (-y₀) (-(3 / 2 : ℝ)) σ‖ ≤
      37000000 / Real.log x * (x ^ σ / H ^ 2) := by
    have hlog6 : Real.log (3 + 3 : ℝ) ≤ 2 := by
      rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [hsq]; nlinarith [Real.exp_one_gt_d9]
    have hM3 : 320 * (Real.log (3 + 3 : ℝ) + 25) ^ 2 ≤ 240000 := by
      have hnn : 0 ≤ Real.log (3 + 3 : ℝ) := Real.log_nonneg (by norm_num)
      nlinarith
    have hseg : ∀ (v : ℝ), |v| = y₀ →
        ‖Rectangle.horizontalEdge fB v (-(3 / 2 : ℝ)) σ‖ ≤
          18500000 / Real.log x * (x ^ σ / H ^ 2) := by
      intro v hv
      rw [Rectangle.horizontalEdge, norm_div, h2piI_norm]
      have hint : ‖∫ u in (-(3 / 2 : ℝ))..σ, fB (Rectangle.xy u v)‖ ≤
          ∫ u in (-(3 / 2 : ℝ))..σ, (240000 * (460 / H ^ 2)) * x ^ u := by
        refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
          ((continuous_const.mul hCont_xu).intervalIntegrable _ _)
        filter_upwards with u hu
        dsimp only [fB, g, Rectangle.xy]
        rw [norm_mul, norm_mul, norm_neg, hexp_re]
        have huIcc : u ∈ Set.Icc (-(3 / 2 : ℝ)) 2 := ⟨hu.1.le, hu.2.trans hσ2⟩
        have hL : ‖logDeriv riemannZeta ((u : ℂ) + (v : ℂ) * I)‖ ≤ 240000 := by
          rcases eq_or_eq_neg_of_abs_eq hv with rfl | rfl
          · exact (hy₀_bound u huIcc).1.trans hM3
          · exact (hy₀_bound u huIcc).2.trans hM3
        have hs6 : ‖(u : ℂ) + (v : ℂ) * I‖ ≤ 6 := by
          calc ‖(u : ℂ) + (v : ℂ) * I‖ ≤ |((u : ℂ) + (v : ℂ) * I).re| + |((u : ℂ) + (v : ℂ) * I).im| :=
                Complex.norm_le_abs_re_add_abs_im _
            _ = |u| + |v| := by simp
            _ ≤ 2 + 3 := add_le_add (abs_le.mpr ⟨by linarith [hu.1], hu.2.trans hσ2⟩) (by rw [hv]; linarith)
            _ ≤ 6 := by norm_num
        have h1 := mul_le_mul (mul_le_mul_of_nonneg_right hL (Real.rpow_pos_of_pos hxPos u).le)
          (hB_small _ hs6) (norm_nonneg _) (by positivity)
        exact h1.trans_eq (by ring)
      rw [intervalIntegral.integral_const_mul] at hint
      have hcoeff : 240000 * 460 / (2 * Real.pi) ≤ 18500000 := by
        rw [div_le_iff₀ (by positivity)]; linarith [Real.pi_gt_three]
      calc ‖∫ u in (-(3 / 2 : ℝ))..σ, fB (Rectangle.xy u v)‖ / (2 * Real.pi)
          ≤ ((240000 * (460 / H ^ 2)) * ∫ u in (-(3 / 2 : ℝ))..σ, x ^ u) / (2 * Real.pi) :=
            div_le_div_of_nonneg_right hint (by positivity)
        _ ≤ ((240000 * (460 / H ^ 2)) * (x ^ σ / Real.log x)) / (2 * Real.pi) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hint_xu (by positivity)) (by positivity)
        _ = (240000 * 460 / (2 * Real.pi)) * (x ^ σ / H ^ 2 / Real.log x) := by ring
        _ ≤ 18500000 * (x ^ σ / H ^ 2 / Real.log x) :=
            mul_le_mul_of_nonneg_right hcoeff (by positivity)
        _ = 18500000 / Real.log x * (x ^ σ / H ^ 2) := by ring
    calc ‖-Rectangle.horizontalEdge fB y₀ (-(3 / 2 : ℝ)) σ -
            Rectangle.horizontalEdge fB (-y₀) (-(3 / 2 : ℝ)) σ‖
        ≤ ‖-Rectangle.horizontalEdge fB y₀ (-(3 / 2 : ℝ)) σ‖ +
          ‖Rectangle.horizontalEdge fB (-y₀) (-(3 / 2 : ℝ)) σ‖ := norm_sub_le _ _
      _ = ‖Rectangle.horizontalEdge fB y₀ (-(3 / 2 : ℝ)) σ‖ +
          ‖Rectangle.horizontalEdge fB (-y₀) (-(3 / 2 : ℝ)) σ‖ := by rw [norm_neg]
      _ ≤ 18500000 / Real.log x * (x ^ σ / H ^ 2) + 18500000 / Real.log x * (x ^ σ / H ^ 2) :=
          add_le_add (hseg y₀ (abs_of_pos (by linarith))) (hseg (-y₀) (by rw [abs_neg, abs_of_pos (by linarith)]))
      _ = 37000000 / Real.log x * (x ^ σ / H ^ 2) := by ring
  -- Piece 5: Horizontal edges at `±H'` of `fp` and `fn`
  have hB5 : ‖Rectangle.horizontalEdge fp H' (-(3 / 2 : ℝ)) σ -
      Rectangle.horizontalEdge fn (-H') (-(3 / 2 : ℝ)) σ‖ ≤
      35000 * (Real.log (H + 3) + 25) ^ 2 / Real.log x * (x ^ σ / H ^ 2) := by
    set MH : ℝ := 320 * (Real.log (H + 3) + 25) ^ 2
    have hMH_nn : 0 ≤ MH := by positivity
    have htop : ‖Rectangle.horizontalEdge fp H' (-(3 / 2 : ℝ)) σ‖ ≤
        (1 / (2 * Real.pi)) * (MH * (320 / H ^ 2) * (x ^ σ / Real.log x)) := by
      rw [Rectangle.horizontalEdge, norm_div, h2piI_norm]
      have hint : ‖∫ u in (-(3 / 2 : ℝ))..σ, fp (Rectangle.xy u H')‖ ≤
          ∫ u in (-(3 / 2 : ℝ))..σ, (MH * (320 / H ^ 2)) * x ^ u := by
        refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
          ((continuous_const.mul hCont_xu).intervalIntegrable _ _)
        filter_upwards with u hu
        dsimp only [fp, g, Rectangle.xy]
        rw [norm_mul, norm_mul, norm_neg, hexp_re]
        have huIcc : u ∈ Set.Icc (-(3 / 2 : ℝ)) 2 := ⟨hu.1.le, hu.2.trans hσ2⟩
        have hL := (hH'_bound u huIcc).1
        have hK := hTop_small ((u : ℂ) + (H' : ℂ) * I) (by simp; exact hu.1.le) (by simp; exact hu.2.trans hσ2)
          (by simp; linarith [hH'_lo]) (by simp; exact hH'_lt_H.le) (fun h => by
            have := congrArg Complex.im h; simp at this; linarith)
        have h1 := mul_le_mul (mul_le_mul_of_nonneg_right hL (Real.rpow_pos_of_pos hxPos u).le) hK
          (norm_nonneg _) (by positivity)
        exact h1.trans_eq (by ring)
      rw [intervalIntegral.integral_const_mul] at hint
      calc ‖∫ u in (-(3 / 2 : ℝ))..σ, fp (Rectangle.xy u H')‖ / (2 * Real.pi)
          ≤ ((MH * (320 / H ^ 2)) * ∫ u in (-(3 / 2 : ℝ))..σ, x ^ u) / (2 * Real.pi) :=
            div_le_div_of_nonneg_right hint (by positivity)
        _ ≤ ((MH * (320 / H ^ 2)) * (x ^ σ / Real.log x)) / (2 * Real.pi) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hint_xu (by positivity)) (by positivity)
        _ = (1 / (2 * Real.pi)) * (MH * (320 / H ^ 2) * (x ^ σ / Real.log x)) := by ring
    have hbot : ‖Rectangle.horizontalEdge fn (-H') (-(3 / 2 : ℝ)) σ‖ ≤
        (1 / (2 * Real.pi)) * (MH * (320 / H ^ 2) * (x ^ σ / Real.log x)) := by
      rw [Rectangle.horizontalEdge, norm_div, h2piI_norm]
      have hint : ‖∫ u in (-(3 / 2 : ℝ))..σ, fn (Rectangle.xy u (-H'))‖ ≤
          ∫ u in (-(3 / 2 : ℝ))..σ, (MH * (320 / H ^ 2)) * x ^ u := by
        refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
          ((continuous_const.mul hCont_xu).intervalIntegrable _ _)
        filter_upwards with u hu
        dsimp only [fn, g, Rectangle.xy]
        rw [norm_mul, norm_mul, norm_neg, hexp_re]
        have huIcc : u ∈ Set.Icc (-(3 / 2 : ℝ)) 2 := ⟨hu.1.le, hu.2.trans hσ2⟩
        have hL := (hH'_bound u huIcc).2
        have hK := hBot_small ((u : ℂ) + ((-H' : ℝ) : ℂ) * I) (by simp; exact hu.1.le) (by simp; exact hu.2.trans hσ2)
          (by simp; linarith) (by simp; linarith) (fun h => by
            have := congrArg Complex.im h; simp at this; linarith)
        have h1 := mul_le_mul (mul_le_mul_of_nonneg_right hL (Real.rpow_pos_of_pos hxPos u).le) hK
          (norm_nonneg _) (by positivity)
        exact h1.trans_eq (by ring)
      rw [intervalIntegral.integral_const_mul] at hint
      calc ‖∫ u in (-(3 / 2 : ℝ))..σ, fn (Rectangle.xy u (-H'))‖ / (2 * Real.pi)
          ≤ ((MH * (320 / H ^ 2)) * ∫ u in (-(3 / 2 : ℝ))..σ, x ^ u) / (2 * Real.pi) :=
            div_le_div_of_nonneg_right hint (by positivity)
        _ ≤ ((MH * (320 / H ^ 2)) * (x ^ σ / Real.log x)) / (2 * Real.pi) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hint_xu (by positivity)) (by positivity)
        _ = (1 / (2 * Real.pi)) * (MH * (320 / H ^ 2) * (x ^ σ / Real.log x)) := by ring
    have hcoeff : 2 * (1 / (2 * Real.pi)) * 320 * 320 ≤ 35000 := by
      have : 2 * (1 / (2 * Real.pi)) * 320 * 320 = 102400 / Real.pi := by field_simp [Real.pi_ne_zero]; ring
      rw [this, div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
    have hnn : 0 ≤ (Real.log (H + 3) + 25) ^ 2 / Real.log x * (x ^ σ / H ^ 2) := by positivity
    calc ‖Rectangle.horizontalEdge fp H' (-(3 / 2 : ℝ)) σ -
            Rectangle.horizontalEdge fn (-H') (-(3 / 2 : ℝ)) σ‖
        ≤ ‖Rectangle.horizontalEdge fp H' (-(3 / 2 : ℝ)) σ‖ +
          ‖Rectangle.horizontalEdge fn (-H') (-(3 / 2 : ℝ)) σ‖ := norm_sub_le _ _
      _ ≤ (1 / (2 * Real.pi)) * (MH * (320 / H ^ 2) * (x ^ σ / Real.log x)) +
          (1 / (2 * Real.pi)) * (MH * (320 / H ^ 2) * (x ^ σ / Real.log x)) := add_le_add htop hbot
      _ = (2 * (1 / (2 * Real.pi)) * 320 * 320) * ((Real.log (H + 3) + 25) ^ 2 / Real.log x * (x ^ σ / H ^ 2)) := by
            dsimp only [MH]; ring
      _ ≤ 35000 * ((Real.log (H + 3) + 25) ^ 2 / Real.log x * (x ^ σ / H ^ 2)) :=
          mul_le_mul_of_nonneg_right hcoeff hnn
      _ = 35000 * (Real.log (H + 3) + 25) ^ 2 / Real.log x * (x ^ σ / H ^ 2) := by ring
  -- Piece 6: Left vertical edge `Re(s) = -3/2`
  have hB6 : ‖Rectangle.verticalEdge fp (-(3 / 2 : ℝ)) y₀ H' +
      Rectangle.verticalEdge fn (-(3 / 2 : ℝ)) (-H') (-y₀) +
      Rectangle.verticalEdge fm (-(3 / 2 : ℝ)) (-y₀) y₀‖ ≤
      2 * H * (14 + Real.log (3 + H)) / x ^ (3 / 2 : ℝ) := by
    have hlogH_nn : 0 ≤ Real.log (3 + H) := Real.log_nonneg (by linarith)
    have hx32 : x ^ (-(3 / 2 : ℝ)) = 1 / x ^ (3 / 2 : ℝ) := by rw [Real.rpow_neg hxPos.le, one_div]
    have hseg : ∀ (K : ℂ → ℂ) (c d : ℝ), c ≤ d → -H ≤ c → d ≤ H →
        (∀ y : ℝ, |y| ≤ H → ‖K (-(3 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ 4) →
        ‖Rectangle.verticalEdge (fun s => g s * K s) (-(3 / 2 : ℝ)) c d‖ ≤
          ((14 + Real.log (3 + H)) * (4 / x ^ (3 / 2 : ℝ))) * (d - c) / (2 * Real.pi) := by
      intro K c d hcd hc hd hK
      rw [Rectangle.verticalEdge, norm_div, h2pi_norm]
      have hint : ‖∫ y in c..d, g (Rectangle.xy (-(3 / 2 : ℝ)) y) * K (Rectangle.xy (-(3 / 2 : ℝ)) y)‖ ≤
          ((14 + Real.log (3 + H)) * (4 / x ^ (3 / 2 : ℝ))) * |d - c| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
        rw [Set.uIoc_of_le hcd] at hy
        have hyH : |y| ≤ H := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hexp_left : ‖Complex.exp (Rectangle.xy (-(3 / 2 : ℝ)) y * (t : ℂ))‖ = 1 / x ^ (3 / 2 : ℝ) := by
          simpa [Rectangle.xy, hx32] using hexp_re (-(3 / 2 : ℝ)) y
        have hxy : Rectangle.xy (-(3 / 2 : ℝ)) y = -(3 / 2 : ℂ) + (y : ℂ) * I := by
          simp [Rectangle.xy]
        dsimp only [g]
        rw [norm_mul, norm_mul, norm_neg, hexp_left, hxy]
        have hL : ‖logDeriv riemannZeta (-(3 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ 14 + Real.log (3 + H) :=
          (norm_logDeriv_riemannZeta_neg_three_halves y).trans
            (add_le_add le_rfl (Real.log_le_log (by positivity : (0 : ℝ) < 3 + |y|) (by linarith : 3 + |y| ≤ 3 + H)))
        have h1 := mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ 1 / x ^ (3 / 2 : ℝ))
        have h2 := mul_le_mul h1 (hK y hyH) (norm_nonneg _) (by positivity)
        exact h2.trans_eq (by ring)
      rw [abs_of_nonneg (by linarith)] at hint
      exact div_le_div_of_nonneg_right hint (by positivity)
    have h1 := hseg K_pos y₀ H' hy₀_lt_H'.le (by linarith) hH'_lt_H.le (fun y hy => (hLeft_bound y hy).2.1)
    have h2 := hseg K_neg (-H') (-y₀) (by linarith) (by linarith) (by linarith) (fun y hy => (hLeft_bound y hy).2.2)
    have h3 := hseg A (-y₀) y₀ (by linarith) (by linarith) (by linarith) (fun y hy => (hLeft_bound y hy).1)
    have htri : ‖Rectangle.verticalEdge fp (-(3 / 2 : ℝ)) y₀ H' +
        Rectangle.verticalEdge fn (-(3 / 2 : ℝ)) (-H') (-y₀) +
        Rectangle.verticalEdge fm (-(3 / 2 : ℝ)) (-y₀) y₀‖ ≤
        ‖Rectangle.verticalEdge fp (-(3 / 2 : ℝ)) y₀ H'‖ +
        ‖Rectangle.verticalEdge fn (-(3 / 2 : ℝ)) (-H') (-y₀)‖ +
        ‖Rectangle.verticalEdge fm (-(3 / 2 : ℝ)) (-y₀) y₀‖ := by
      have t1 := norm_add_le (Rectangle.verticalEdge fp (-(3 / 2 : ℝ)) y₀ H' +
        Rectangle.verticalEdge fn (-(3 / 2 : ℝ)) (-H') (-y₀))
        (Rectangle.verticalEdge fm (-(3 / 2 : ℝ)) (-y₀) y₀)
      have t2 := norm_add_le (Rectangle.verticalEdge fp (-(3 / 2 : ℝ)) y₀ H')
        (Rectangle.verticalEdge fn (-(3 / 2 : ℝ)) (-H') (-y₀))
      linarith
    have hsum_len : (H' - y₀) + (-y₀ - -H') + (y₀ - -y₀) = 2 * H' := by ring
    have h4pi : 4 * (2 * H') / (2 * Real.pi) ≤ 2 * H := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
    have hnn : 0 ≤ (14 + Real.log (3 + H)) / x ^ (3 / 2 : ℝ) := by positivity
    calc ‖Rectangle.verticalEdge fp (-(3 / 2 : ℝ)) y₀ H' +
            Rectangle.verticalEdge fn (-(3 / 2 : ℝ)) (-H') (-y₀) +
            Rectangle.verticalEdge fm (-(3 / 2 : ℝ)) (-y₀) y₀‖
        ≤ (4 * (2 * H') / (2 * Real.pi)) * ((14 + Real.log (3 + H)) / x ^ (3 / 2 : ℝ)) := by
            have heq : ((14 + Real.log (3 + H)) * (4 / x ^ (3 / 2 : ℝ))) * (H' - y₀) / (2 * Real.pi) +
                ((14 + Real.log (3 + H)) * (4 / x ^ (3 / 2 : ℝ))) * (-y₀ - -H') / (2 * Real.pi) +
                ((14 + Real.log (3 + H)) * (4 / x ^ (3 / 2 : ℝ))) * (y₀ - -y₀) / (2 * Real.pi) =
                (4 * (2 * H') / (2 * Real.pi)) * ((14 + Real.log (3 + H)) / x ^ (3 / 2 : ℝ)) := by ring
            linarith
      _ ≤ (2 * H) * ((14 + Real.log (3 + H)) / x ^ (3 / 2 : ℝ)) := mul_le_mul_of_nonneg_right h4pi hnn
      _ = 2 * H * (14 + Real.log (3 + H)) / x ^ (3 / 2 : ℝ) := by ring
  -- Piece 7: Low-zero `B(ρ)` adjustment on `I_mid` (`|Im ρ| < y₀ ≤ 11/4`)
  have hB7 : ‖∑ i ∈ I_mid, Complex.exp (riemannXiZeros i * (t : ℂ)) *
      (if 0 < (riemannXiZeros i).im then B (riemannXiZeros i) else -B (riemannXiZeros i))‖ ≤
      100000 * (Real.sqrt x / H ^ 2) := by
    obtain ⟨hfin2, hcard2⟩ := ncard_zeros_near_le (T := 2) le_rfl
    have hsub : (↑I_mid : Set RiemannXiZerosIndex) ⊆ {i | |(|(riemannXiZeros i).im| - 2)| ≤ 2} := by
      intro i hi
      have h := (hmem_Imid i).mp (Finset.mem_coe.mp hi)
      have hab : |(riemannXiZeros i).im| < y₀ := abs_lt.mpr h
      show |(|(riemannXiZeros i).im| - 2)| ≤ 2
      rw [abs_le]; constructor <;> linarith [abs_nonneg (riemannXiZeros i).im]
    have hcard_mid : (I_mid.card : ℝ) ≤ 140 := by
      have h1 := Set.ncard_le_ncard hsub hfin2
      rw [Set.ncard_coe_finset] at h1
      have h2 : (I_mid.card : ℝ) ≤ 6 * Real.log (2 + 3 : ℝ) + 120 :=
        (by exact_mod_cast h1 : (I_mid.card : ℝ) ≤ _).trans hcard2
      have hlog5 : Real.log (2 + 3 : ℝ) ≤ 2 := by
        rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
        have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [hsq]; nlinarith [Real.exp_one_gt_d9]
      linarith
    have hpt : ∀ i ∈ I_mid,
        ‖Complex.exp (riemannXiZeros i * (t : ℂ)) *
          (if 0 < (riemannXiZeros i).im then B (riemannXiZeros i) else -B (riemannXiZeros i))‖ ≤
        Real.sqrt x * (460 / H ^ 2) := fun i hi => by
      have h := (hmem_Imid i).mp hi
      have hre : (riemannXiZeros i).re = 1 / 2 := riemannXiZeros_re_eq_half i
      have hexp_sq : ‖Complex.exp (riemannXiZeros i * (t : ℂ))‖ = Real.sqrt x := by
        rw [Complex.norm_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hxPos]
        congr 1; simp [hre, t]; ring
      have hρ6 : ‖riemannXiZeros i‖ ≤ 6 := by
        calc ‖riemannXiZeros i‖ ≤ |(riemannXiZeros i).re| + |(riemannXiZeros i).im| :=
              Complex.norm_le_abs_re_add_abs_im _
          _ = 1 / 2 + |(riemannXiZeros i).im| := by rw [hre, abs_of_pos (by norm_num)]
          _ ≤ 1 / 2 + y₀ := by linarith [abs_lt.mpr h]
          _ ≤ 6 := by linarith
      rw [norm_mul, hexp_sq]
      have hBn : ‖if 0 < (riemannXiZeros i).im then B (riemannXiZeros i) else -B (riemannXiZeros i)‖ ≤
          460 / H ^ 2 := by
        split_ifs
        · exact hB_small _ hρ6
        · rw [norm_neg]; exact hB_small _ hρ6
      exact mul_le_mul_of_nonneg_left hBn (Real.sqrt_nonneg x)
    calc ‖∑ i ∈ I_mid, Complex.exp (riemannXiZeros i * (t : ℂ)) *
            (if 0 < (riemannXiZeros i).im then B (riemannXiZeros i) else -B (riemannXiZeros i))‖
        ≤ ∑ i ∈ I_mid, ‖Complex.exp (riemannXiZeros i * (t : ℂ)) *
            (if 0 < (riemannXiZeros i).im then B (riemannXiZeros i) else -B (riemannXiZeros i))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _i ∈ I_mid, (Real.sqrt x * (460 / H ^ 2)) := Finset.sum_le_sum hpt
      _ = (I_mid.card : ℝ) * (Real.sqrt x * (460 / H ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 140 * (Real.sqrt x * (460 / H ^ 2)) := mul_le_mul_of_nonneg_right hcard_mid (by positivity)
      _ = (140 * 460) * (Real.sqrt x / H ^ 2) := by ring
      _ ≤ 100000 * (Real.sqrt x / H ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  -- Piece 8: Top-band zeros `H' < |Im ρ| ≤ H` (`I_top`)
  have hB8 : ‖∑ i ∈ I_top, Z_term i‖ ≤
      320 * (6 * Real.log (H + 3) + 120) * (Real.sqrt x / H ^ 2) := by
    obtain ⟨hfinH, hcardH⟩ := ncard_zeros_near_le (T := H) (by linarith)
    have hsub : (↑I_top : Set RiemannXiZerosIndex) ⊆ {i | |(|(riemannXiZeros i).im| - H)| ≤ 2} := by
      intro i hi
      have ⟨hm, hgt⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
      have hle : |(riemannXiZeros i).im| ≤ H := (mem_zerosUpTo i).mp hm
      show |(|(riemannXiZeros i).im| - H)| ≤ 2
      rw [abs_le]; constructor <;> linarith
    have hcard_top : (I_top.card : ℝ) ≤ 6 * Real.log (H + 3) + 120 := by
      have h1 := Set.ncard_le_ncard hsub hfinH
      rw [Set.ncard_coe_finset] at h1
      exact (by exact_mod_cast h1 : (I_top.card : ℝ) ≤ _).trans hcardH
    have hpt : ∀ i ∈ I_top, ‖Z_term i‖ ≤ Real.sqrt x * (320 / H ^ 2) := fun i hi => by
      have ⟨hm, hgt⟩ := Finset.mem_filter.mp hi
      have hle : |(riemannXiZeros i).im| ≤ H := (mem_zerosUpTo i).mp hm
      have hre : (riemannXiZeros i).re = 1 / 2 := riemannXiZeros_re_eq_half i
      have hexp_sq : ‖Complex.exp (riemannXiZeros i * (t : ℂ))‖ = Real.sqrt x := by
        rw [Complex.norm_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hxPos]
        congr 1; simp [hre, t]; ring
      dsimp only [Z_term]
      rw [norm_mul, hexp_sq]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg x)
      split_ifs with hpos
      · rw [abs_of_pos hpos] at hgt hle
        exact hTop_small _ (by linarith) (by linarith) (by linarith) hle (fun h => by
          have := congrArg Complex.re h; simp [hre] at this)
      · have hneg : (riemannXiZeros i).im < 0 := lt_of_le_of_ne (not_lt.mp hpos) (riemannXiZeros_im_ne_zero i)
        rw [abs_of_neg hneg] at hgt hle
        exact hBot_small _ (by linarith) (by linarith) (by linarith) (by linarith) (fun h => by
          have := congrArg Complex.re h; simp [hre] at this)
    calc ‖∑ i ∈ I_top, Z_term i‖ ≤ ∑ i ∈ I_top, ‖Z_term i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ I_top, (Real.sqrt x * (320 / H ^ 2)) := Finset.sum_le_sum hpt
      _ = (I_top.card : ℝ) * (Real.sqrt x * (320 / H ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (6 * Real.log (H + 3) + 120) * (Real.sqrt x * (320 / H ^ 2)) :=
          mul_le_mul_of_nonneg_right hcard_top (by positivity)
      _ = 320 * (6 * Real.log (H + 3) + 120) * (Real.sqrt x / H ^ 2) := by ring
  -- 8. Sum all 8 bounds!
  rw [← hV_right_eq, hMaster_eq]
  have htri : ∀ (a1 a2 a3 a4 a5 a6 a7 a8 : ℂ),
      ‖a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8‖ ≤
        ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖a4‖ + ‖a5‖ + ‖a6‖ + ‖a7‖ + ‖a8‖ := fun a1 a2 a3 a4 a5 a6 a7 a8 => by
    have t1 := norm_add_le (a1 + a2 + a3 + a4 + a5 + a6 + a7) a8
    have t2 := norm_add_le (a1 + a2 + a3 + a4 + a5 + a6) a7
    have t3 := norm_add_le (a1 + a2 + a3 + a4 + a5) a6
    have t4 := norm_add_le (a1 + a2 + a3 + a4) a5
    have t5 := norm_add_le (a1 + a2 + a3) a4
    have t6 := norm_add_le (a1 + a2) a3
    have t7 := norm_add_le a1 a2
    linarith
  refine (htri _ _ _ _ _ _ _ _).trans ?_
  have hnn_s : 0 ≤ (x ^ σ / H ^ 2) * (1 / (σ - 1) + 8) := by
    have : 0 < 1 / (σ - 1) := one_div_pos.mpr (by linarith); positivity
  have htot :
      2 + 110 * (x ^ σ / H ^ 2) * (1 / (σ - 1) + 8) + 500 * (x ^ σ / H ^ 2) * (1 / (σ - 1) + 8) +
        37000000 / Real.log x * (x ^ σ / H ^ 2) +
        35000 * (Real.log (H + 3) + 25) ^ 2 / Real.log x * (x ^ σ / H ^ 2) +
        2 * H * (14 + Real.log (3 + H)) / x ^ (3 / 2 : ℝ) +
        100000 * (Real.sqrt x / H ^ 2) +
        320 * (6 * Real.log (H + 3) + 120) * (Real.sqrt x / H ^ 2) ≤ gvErrConst σ H x := by
    have heq : gvErrConst σ H x -
        (2 + 110 * (x ^ σ / H ^ 2) * (1 / (σ - 1) + 8) + 500 * (x ^ σ / H ^ 2) * (1 / (σ - 1) + 8) +
          37000000 / Real.log x * (x ^ σ / H ^ 2) +
          35000 * (Real.log (H + 3) + 25) ^ 2 / Real.log x * (x ^ σ / H ^ 2) +
          2 * H * (14 + Real.log (3 + H)) / x ^ (3 / 2 : ℝ) +
          100000 * (Real.sqrt x / H ^ 2) +
          320 * (6 * Real.log (H + 3) + 120) * (Real.sqrt x / H ^ 2)) =
        90 * ((x ^ σ / H ^ 2) * (1 / (σ - 1) + 8)) := by unfold gvErrConst; ring
    linarith
  linarith [hB1, hB2, hB3, hB4, hB5, hB6, hB7, hB8, htot]

/-! ### 3. Specializations to `psiGVM` and `psiGVm` -/

lemma continuousAt_cBernPos_zero : ContinuousAt cBernPos 0 := by
  have hcontD : ContinuousAt cBernDenom 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min (1 / 2) (ε / 2), lt_min (by norm_num) (by linarith), fun z hz => ?_⟩
    rw [dist_zero_right] at hz
    rw [dist_eq_norm]
    have h1 := norm_cBernDenom_sub_le (z := z) (w := 0) (lt_of_lt_of_le hz (min_le_left _ _)).le (by simp)
    rw [sub_zero] at h1
    have h2 : ‖z‖ < ε / 2 := lt_of_lt_of_le hz (min_le_right _ _)
    linarith
  exact hcontD.inv₀ (by rw [cBernDenom_zero]; exact one_ne_zero)

lemma gvAM_res_zero {H : ℝ} (hH : 0 < H) :
    Tendsto (fun s : ℂ => gvAM H s * s) (𝓝[≠] 0) (𝓝 1) := by
  have h1 : Tendsto (fun s : ℂ => cBernPos (2 * (Real.pi : ℂ) * s / (H : ℂ))) (𝓝[≠] 0) (𝓝 1) := by
    have harg : Tendsto (fun s : ℂ => 2 * (Real.pi : ℂ) * s / (H : ℂ)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun s : ℂ => 2 * (Real.pi : ℂ) * s / (H : ℂ)) 0 :=
        (by fun_prop : Continuous fun s : ℂ => 2 * (Real.pi : ℂ) * s / (H : ℂ)).continuousAt
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    have hcomp : Tendsto (fun s : ℂ => cBernPos (2 * (Real.pi : ℂ) * s / (H : ℂ))) (𝓝[≠] 0) (𝓝 (cBernPos 0)) :=
      continuousAt_cBernPos_zero.tendsto.comp harg
    rwa [cBernPos_zero] at hcomp
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
  have harg : 2 * (Real.pi : ℂ) * s / (H : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) hs)
      (by exact_mod_cast hH.ne')
  rw [cBernPos_eq_of_ne harg, gvAM]
  have hneg : -(2 * (Real.pi : ℂ) * s / (H : ℂ)) = -2 * (Real.pi : ℂ) * s / (H : ℂ) := by ring
  rw [hneg]; ring

lemma gvAM_one {H : ℝ} (hH : 0 < H) :
    gvAM H 1 = (bernPos (2 * Real.pi / H) : ℂ) := by
  unfold gvAM
  rw [bernPos_eq_of_ne (by positivity : 2 * Real.pi / H ≠ 0)]
  push_cast
  have hneg : -2 * (Real.pi : ℂ) * 1 / (H : ℂ) = -(2 * (Real.pi : ℂ) / (H : ℂ)) := by ring
  rw [hneg]

lemma gvAm_one {H : ℝ} (hH : 0 < H) :
    gvAm H 1 = (bernNeg (2 * Real.pi / H) : ℂ) := by
  unfold gvAm
  rw [gvAM_one hH, bernPos_eq_add_bernNeg (2 * Real.pi / H)]
  push_cast; ring

/-- Majorant zero-term `exp(ρ log x) * K_M^{sgn(Im ρ)}(ρ)`. -/
def gvZeroTermM (σ H x : ℝ) (ρ : ℂ) : ℂ :=
  Complex.exp (ρ * (Real.log x : ℂ)) *
    (if 0 < ρ.im then gvKM_pos σ H ρ else gvKM_neg σ H ρ)

/-- Minorant zero-term `exp(ρ log x) * K_m^{sgn(Im ρ)}(ρ)`. -/
def gvZeroTermm (σ H x : ℝ) (ρ : ℂ) : ℂ :=
  Complex.exp (ρ * (Real.log x : ℂ)) *
    (if 0 < ρ.im then gvKm_pos σ H ρ else gvKm_neg σ H ρ)

/-- **Zero-Tail Graham–Vaaler Majorant Explicit Formula (under OpenAI Family 384)**. -/
theorem explicit_formula_gvM_OAI_RH {σ H x : ℝ}
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (hH : 200 ≤ H) (hx : 3 ≤ x) :
    ‖(psiGVM σ H x : ℂ) - (x : ℂ) * (bernPos (2 * Real.pi / H) : ℂ) +
      ∑ i ∈ zerosUpTo H, gvZeroTermM σ H x (riemannXiZeros i)‖ ≤
      gvErrConst σ H x := by
  have hHpos : 0 < H := by linarith
  have hσ0 : 0 < σ := by linarith
  rw [psiGVM_eq_vertical_integral hσ1 hHpos (by linarith), ← gvAM_one hHpos]
  refine explicit_formula_gv_core hσ1 hσ2 hH hx (gvAM H) (gvBM σ H) (gvKM_pos σ H) (gvKM_neg σ H)
    (fun _ => rfl) (fun _ => rfl) (gvAM_res_zero hHpos) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s him hs0
    unfold gvAM
    have hden : 1 - Complex.exp (-2 * (Real.pi : ℂ) * s / (H : ℂ)) ≠ 0 := by
      by_cases hi : s.im = 0
      · have hre : s.re ≠ 0 := fun hr => hs0 (Complex.ext hr hi)
        exact one_sub_exp_gv_ne_zero_of_re_ne hHpos hre
      · exact one_sub_exp_gv_ne_zero_of_im_mem hHpos (abs_pos.mpr hi) him
    exact differentiableAt_const _ |>.div (by fun_prop) hden
  · intro s h1 h2
    have hne : ∀ᶠ w in 𝓝 s, w ≠ 0 := (isOpen_ne.mem_nhds (fun h => by subst h; simp at h1))
    have hEq : gvKM_pos σ H =ᶠ[𝓝 s] fun w =>
        (2 * (Real.pi : ℂ) / (H : ℂ)) * (1 + I * w / (H : ℂ)) /
          (1 - Complex.exp (-2 * (Real.pi : ℂ) * w / (H : ℂ))) -
        (I / (H : ℂ)) * (bernPos (2 * Real.pi * σ / H) : ℂ) := by
      filter_upwards [hne] with w hw; exact gvKM_pos_eq_formula hHpos hw
    rw [hEq.differentiableAt_iff]
    have hden : 1 - Complex.exp (-2 * (Real.pi : ℂ) * s / (H : ℂ)) ≠ 0 :=
      one_sub_exp_gv_ne_zero_of_im_mem hHpos (by rw [abs_of_pos h1]; exact h1) (by rw [abs_of_pos h1]; exact h2)
    exact ((by fun_prop : DifferentiableAt ℂ (fun w => (2 * (Real.pi : ℂ) / (H : ℂ)) * (1 + I * w / (H : ℂ))) s).div
      (by fun_prop) hden).sub (differentiableAt_const _)
  · intro s h1 h2
    have hne : ∀ᶠ w in 𝓝 s, w ≠ 0 := (isOpen_ne.mem_nhds (fun h => by subst h; simp at h2))
    have hEq : gvKM_neg σ H =ᶠ[𝓝 s] fun w =>
        (2 * (Real.pi : ℂ) / (H : ℂ)) * (1 - I * w / (H : ℂ)) /
          (1 - Complex.exp (-2 * (Real.pi : ℂ) * w / (H : ℂ))) +
        (I / (H : ℂ)) * (bernPos (2 * Real.pi * σ / H) : ℂ) := by
      filter_upwards [hne] with w hw; exact gvKM_neg_eq_formula hHpos hw
    rw [hEq.differentiableAt_iff]
    have hden : 1 - Complex.exp (-2 * (Real.pi : ℂ) * s / (H : ℂ)) ≠ 0 :=
      one_sub_exp_gv_ne_zero_of_im_mem hHpos (by rw [abs_of_neg h2]; linarith) (by rw [abs_of_neg h2]; linarith)
    exact ((by fun_prop : DifferentiableAt ℂ (fun w => (2 * (Real.pi : ℂ) / (H : ℂ)) * (1 - I * w / (H : ℂ))) s).div
      (by fun_prop) hden).add (differentiableAt_const _)
  · unfold gvAM
    exact continuous_const.div (by fun_prop) fun y =>
      one_sub_exp_gv_ne_zero_of_re_ne hHpos (by simp; linarith)
  · have hEq : (fun y : ℝ => gvBM σ H ((σ : ℂ) + (y : ℂ) * I)) = fun y : ℝ =>
        (I / (H : ℂ)) * ((2 * (Real.pi : ℂ) * ((σ : ℂ) + (y : ℂ) * I) / (H : ℂ)) /
          (1 - Complex.exp (-2 * (Real.pi : ℂ) * ((σ : ℂ) + (y : ℂ) * I) / (H : ℂ))) -
          (bernPos (2 * Real.pi * σ / H) : ℂ)) := by
      ext y; unfold gvBM
      have harg : 2 * (Real.pi : ℂ) * ((σ : ℂ) + (y : ℂ) * I) / (H : ℂ) ≠ 0 :=
        div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
          (fun h => by have := congrArg Complex.re h; simp at this; linarith)) (by exact_mod_cast hHpos.ne')
      rw [cBernPos_eq_of_ne harg]
      have hneg : -(2 * (Real.pi : ℂ) * ((σ : ℂ) + (y : ℂ) * I) / (H : ℂ)) =
          -2 * (Real.pi : ℂ) * ((σ : ℂ) + (y : ℂ) * I) / (H : ℂ) := by ring
      rw [hneg]
    rw [hEq]
    have hnum : Continuous (fun y : ℝ => 2 * (Real.pi : ℂ) * ((σ : ℂ) + (y : ℂ) * I) / (H : ℂ)) := by fun_prop
    have hden : Continuous (fun y : ℝ => 1 - Complex.exp (-2 * (Real.pi : ℂ) * ((σ : ℂ) + (y : ℂ) * I) / (H : ℂ))) := by fun_prop
    exact continuous_const.mul ((hnum.div hden fun y =>
      one_sub_exp_gv_ne_zero_of_re_ne hHpos (by simp; linarith)).sub continuous_const)
  · intro s hs
    have h1 := norm_gvBM_le hσ0 hσ2 hH hs
    have hdiff : ‖s - (σ : ℂ)‖ ≤ 8 := by
      calc ‖s - (σ : ℂ)‖ ≤ ‖s‖ + ‖(σ : ℂ)‖ := norm_sub_le _ _
        _ ≤ 6 + 2 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ0]; linarith
        _ = 8 := by norm_num
    exact h1.trans (div_le_div_of_nonneg_right (by nlinarith [Real.pi_lt_d4, Real.pi_pos]) (sq_nonneg H))
  · intro s h1 h2 h3 h4 h5
    exact (norm_gvKM_pos_top_le hσ0 hσ2 hH h1 h2 h3 h4 h5).trans
      (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg H))
  · intro s h1 h2 h3 h4 h5
    exact (norm_gvKM_neg_bot_le hσ0 hσ2 hH h1 h2 h3 h4 h5).trans
      (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg H))
  · intro y hy
    have hA := norm_gvAM_left_le hH y
    have ⟨hp, hn⟩ := norm_gvKM_left_le hσ0 hσ2 hH hy
    exact ⟨by linarith, by linarith, by linarith⟩

/-- **Zero-Tail Graham–Vaaler Minorant Explicit Formula (under OpenAI Family 384)**. -/
theorem explicit_formula_gvm_OAI_RH {σ H x : ℝ}
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (hH : 200 ≤ H) (hx : 3 ≤ x) :
    ‖(psiGVm σ H x : ℂ) - (x : ℂ) * (bernNeg (2 * Real.pi / H) : ℂ) +
      ∑ i ∈ zerosUpTo H, gvZeroTermm σ H x (riemannXiZeros i)‖ ≤
      gvErrConst σ H x := by
  have hHpos : 0 < H := by linarith
  have hσ0 : 0 < σ := by linarith
  rw [psiGVm_eq_vertical_integral hσ1 hHpos (by linarith), ← gvAm_one hHpos]
  refine explicit_formula_gv_core hσ1 hσ2 hH hx (gvAm H) (gvBm σ H) (gvKm_pos σ H) (gvKm_neg σ H)
    (fun _ => rfl) (fun _ => rfl) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hlin : Tendsto (fun s : ℂ => (2 * (Real.pi : ℂ) / (H : ℂ)) * s) (𝓝[≠] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun s : ℂ => (2 * (Real.pi : ℂ) / (H : ℂ)) * s) 0 :=
        (by fun_prop : Continuous fun s : ℂ => (2 * (Real.pi : ℂ) / (H : ℂ)) * s).continuousAt
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    have hsub := (gvAM_res_zero hHpos).sub hlin
    rw [sub_zero] at hsub
    refine hsub.congr' (Eventually.of_forall fun s => by unfold gvAm; ring)
  · intro s him hs0
    unfold gvAm gvAM
    have hden : 1 - Complex.exp (-2 * (Real.pi : ℂ) * s / (H : ℂ)) ≠ 0 := by
      by_cases hi : s.im = 0
      · exact one_sub_exp_gv_ne_zero_of_re_ne hHpos (fun hr => hs0 (Complex.ext hr hi))
      · exact one_sub_exp_gv_ne_zero_of_im_mem hHpos (abs_pos.mpr hi) him
    have hdiv : DifferentiableAt ℂ
        (fun w : ℂ => 2 * (Real.pi : ℂ) / (H : ℂ) / (1 - Complex.exp (-2 * (Real.pi : ℂ) * w / (H : ℂ)))) s :=
      (differentiableAt_const _).div
        (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => 1 - Complex.exp (-2 * (Real.pi : ℂ) * w / (H : ℂ))) s) hden
    exact hdiv.sub (differentiableAt_const _)
  · intro s h1 h2
    have hEq : gvKm_pos σ H = fun w => gvKM_pos σ H w -
        2 * (Real.pi : ℂ) / (H : ℂ) - 2 * (Real.pi : ℂ) * I / (H : ℂ) ^ 2 * (w - (σ : ℂ)) := by
      ext w; unfold gvKm_pos gvKM_pos gvAm gvBm; ring
    rw [hEq]
    have hne : ∀ᶠ w in 𝓝 s, w ≠ 0 := isOpen_ne.mem_nhds (fun h => by subst h; simp at h1)
    have hEqM : gvKM_pos σ H =ᶠ[𝓝 s] fun w =>
        (2 * (Real.pi : ℂ) / (H : ℂ)) * (1 + I * w / (H : ℂ)) /
          (1 - Complex.exp (-2 * (Real.pi : ℂ) * w / (H : ℂ))) -
        (I / (H : ℂ)) * (bernPos (2 * Real.pi * σ / H) : ℂ) := by
      filter_upwards [hne] with w hw; exact gvKM_pos_eq_formula hHpos hw
    have hdM : DifferentiableAt ℂ (gvKM_pos σ H) s := by
      rw [hEqM.differentiableAt_iff]
      have hden : 1 - Complex.exp (-2 * (Real.pi : ℂ) * s / (H : ℂ)) ≠ 0 :=
        one_sub_exp_gv_ne_zero_of_im_mem hHpos (by rw [abs_of_pos h1]; exact h1) (by rw [abs_of_pos h1]; exact h2)
      exact ((by fun_prop : DifferentiableAt ℂ (fun w => (2 * (Real.pi : ℂ) / (H : ℂ)) * (1 + I * w / (H : ℂ))) s).div
        (by fun_prop) hden).sub (differentiableAt_const _)
    exact (hdM.sub (differentiableAt_const _)).sub (by fun_prop)
  · intro s h1 h2
    have hEq : gvKm_neg σ H = fun w => gvKM_neg σ H w -
        2 * (Real.pi : ℂ) / (H : ℂ) + 2 * (Real.pi : ℂ) * I / (H : ℂ) ^ 2 * (w - (σ : ℂ)) := by
      ext w; unfold gvKm_neg gvKM_neg gvAm gvBm; ring
    rw [hEq]
    have hne : ∀ᶠ w in 𝓝 s, w ≠ 0 := isOpen_ne.mem_nhds (fun h => by subst h; simp at h2)
    have hEqM : gvKM_neg σ H =ᶠ[𝓝 s] fun w =>
        (2 * (Real.pi : ℂ) / (H : ℂ)) * (1 - I * w / (H : ℂ)) /
          (1 - Complex.exp (-2 * (Real.pi : ℂ) * w / (H : ℂ))) +
        (I / (H : ℂ)) * (bernPos (2 * Real.pi * σ / H) : ℂ) := by
      filter_upwards [hne] with w hw; exact gvKM_neg_eq_formula hHpos hw
    have hdM : DifferentiableAt ℂ (gvKM_neg σ H) s := by
      rw [hEqM.differentiableAt_iff]
      have hden : 1 - Complex.exp (-2 * (Real.pi : ℂ) * s / (H : ℂ)) ≠ 0 :=
        one_sub_exp_gv_ne_zero_of_im_mem hHpos (by rw [abs_of_neg h2]; linarith) (by rw [abs_of_neg h2]; linarith)
      exact ((by fun_prop : DifferentiableAt ℂ (fun w => (2 * (Real.pi : ℂ) / (H : ℂ)) * (1 - I * w / (H : ℂ))) s).div
        (by fun_prop) hden).add (differentiableAt_const _)
    exact (hdM.sub (differentiableAt_const _)).add (by fun_prop)
  · unfold gvAm gvAM
    exact (continuous_const.div (by fun_prop) fun y =>
      one_sub_exp_gv_ne_zero_of_re_ne hHpos (by simp; linarith)).sub continuous_const
  · unfold gvBm
    have hcontB : Continuous (fun y : ℝ => gvBM σ H ((σ : ℂ) + (y : ℂ) * I)) := by
      have hEq : (fun y : ℝ => gvBM σ H ((σ : ℂ) + (y : ℂ) * I)) = fun y : ℝ =>
          (I / (H : ℂ)) * ((2 * (Real.pi : ℂ) * ((σ : ℂ) + (y : ℂ) * I) / (H : ℂ)) /
            (1 - Complex.exp (-2 * (Real.pi : ℂ) * ((σ : ℂ) + (y : ℂ) * I) / (H : ℂ))) -
            (bernPos (2 * Real.pi * σ / H) : ℂ)) := by
        ext y; unfold gvBM
        have harg : 2 * (Real.pi : ℂ) * ((σ : ℂ) + (y : ℂ) * I) / (H : ℂ) ≠ 0 :=
          div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
            (fun h => by have := congrArg Complex.re h; simp at this; linarith)) (by exact_mod_cast hHpos.ne')
        rw [cBernPos_eq_of_ne harg]
        have hneg : -(2 * (Real.pi : ℂ) * ((σ : ℂ) + (y : ℂ) * I) / (H : ℂ)) =
            -2 * (Real.pi : ℂ) * ((σ : ℂ) + (y : ℂ) * I) / (H : ℂ) := by ring
        rw [hneg]
      rw [hEq]
      have hnum : Continuous (fun y : ℝ => 2 * (Real.pi : ℂ) * ((σ : ℂ) + (y : ℂ) * I) / (H : ℂ)) := by fun_prop
      have hden : Continuous (fun y : ℝ => 1 - Complex.exp (-2 * (Real.pi : ℂ) * ((σ : ℂ) + (y : ℂ) * I) / (H : ℂ))) := by fun_prop
      exact continuous_const.mul ((hnum.div hden fun y =>
        one_sub_exp_gv_ne_zero_of_re_ne hHpos (by simp; linarith)).sub continuous_const)
    exact hcontB.sub (by fun_prop)
  · intro s hs
    have h1 := norm_gvBm_le hσ0 hσ2 hH hs
    have hdiff : ‖s - (σ : ℂ)‖ ≤ 8 := by
      calc ‖s - (σ : ℂ)‖ ≤ ‖s‖ + ‖(σ : ℂ)‖ := norm_sub_le _ _
        _ ≤ 6 + 2 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ0]; linarith
        _ = 8 := by norm_num
    exact h1.trans (div_le_div_of_nonneg_right (by nlinarith [Real.pi_lt_d4, Real.pi_pos]) (sq_nonneg H))
  · intro s h1 h2 h3 h4 h5
    exact norm_gvKm_pos_top_le hσ0 hσ2 hH h1 h2 h3 h4 h5
  · intro s h1 h2 h3 h4 h5
    exact norm_gvKm_neg_bot_le hσ0 hσ2 hH h1 h2 h3 h4 h5
  · intro y hy
    have ⟨hA, hp, hn⟩ := norm_gvKm_left_le hσ0 hσ2 hH hy
    exact ⟨by linarith, hp, hn⟩

/-! ### 4. Midpoint Substitution & Master Zero-Tail `Buthe.PsiBoundOn` Theorems -/

/-- Normalized (`√x` factored out) majorant single-zero contribution at ordinate `γ` on `Re = 1/2`. -/
def gvBoxTermM (σ H x γ : ℝ) : ℝ :=
  (Complex.exp (((γ * Real.log x : ℝ) : ℂ) * I) * gvKM_pos σ H ((1 / 2 : ℂ) + (γ : ℂ) * I)).re

/-- Normalized (`√x` factored out) minorant single-zero contribution at ordinate `γ` on `Re = 1/2`. -/
def gvBoxTermm (σ H x γ : ℝ) : ℝ :=
  (Complex.exp (((γ * Real.log x : ℝ) : ℂ) * I) * gvKm_pos σ H ((1 / 2 : ℂ) + (γ : ℂ) * I)).re

/-- Box midpoint clamped to `[0, H]` (equals `boxMid b` whenever `0 ≤ b.lower ≤ b.upper ≤ H`). -/
def boxClampedMid (H : ℝ) (b : Buthe.ZeroBox) : ℝ :=
  max 0 (min H (boxMid b))

lemma boxClampedMid_eq_boxMid {H : ℝ} {b : Buthe.ZeroBox}
    (h0 : (0 : ℝ) ≤ (b.lower : ℝ)) (hle : (b.lower : ℝ) ≤ (b.upper : ℝ)) (hH : (b.upper : ℝ) ≤ H) :
    boxClampedMid H b = boxMid b := by
  have hm : boxMid b = ((b.lower : ℝ) + (b.upper : ℝ)) / 2 := by unfold boxMid; push_cast; ring
  unfold boxClampedMid
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

/-- Normalized finite zero sum over `boxes` for the Graham–Vaaler majorant. -/
def gvBoxSumM (σ H x : ℝ) (boxes : List Buthe.ZeroBox) : ℝ :=
  2 * (boxes.map fun b => (b.multiplicity : ℝ) * gvBoxTermM σ H x (boxClampedMid H b)).sum

/-- Normalized finite zero sum over `boxes` for the Graham–Vaaler minorant. -/
def gvBoxSumm (σ H x : ℝ) (boxes : List Buthe.ZeroBox) : ℝ :=
  2 * (boxes.map fun b => (b.multiplicity : ℝ) * gvBoxTermm σ H x (boxClampedMid H b)).sum

/-- Explicit midpoint substitution error bound for arbitrary-width `ZeroBox` lists. -/
def gvMidErrConst (boxes : List Buthe.ZeroBox) (Tmax : ℝ) : ℝ :=
  2 * (10 * Tmax + 70) * (boxes.map fun b => (b.multiplicity : ℝ) * boxHalfWidth b).sum

private lemma gvZeroTermM_conj {σ H x : ℝ} (hH : 0 < H) {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρim : ρ.im ≠ 0) :
    gvZeroTermM σ H x (starRingEnd ℂ ρ) = starRingEnd ℂ (gvZeroTermM σ H x ρ) := by
  unfold gvZeroTermM
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
  congr 1
  simp only [Complex.conj_im]
  rcases lt_or_gt_of_ne hρim with hneg | hpos
  · rw [if_pos (by linarith), if_neg (not_lt.mpr hneg.le)]
    have h := gvKM_neg_conj (σ := σ) hH (show starRingEnd ℂ ρ ≠ 0 by rwa [map_ne_zero])
    simpa [Complex.conj_conj] using (congrArg (starRingEnd ℂ) h).symm
  · rw [if_neg (by linarith), if_pos hpos]
    exact gvKM_neg_conj hH hρ0

private lemma gvZeroTermm_conj {σ H x : ℝ} (hH : 0 < H) {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρim : ρ.im ≠ 0) :
    gvZeroTermm σ H x (starRingEnd ℂ ρ) = starRingEnd ℂ (gvZeroTermm σ H x ρ) := by
  unfold gvZeroTermm
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
  congr 1
  simp only [Complex.conj_im]
  rcases lt_or_gt_of_ne hρim with hneg | hpos
  · rw [if_pos (by linarith), if_neg (not_lt.mpr hneg.le)]
    have h := gvKm_neg_conj (σ := σ) hH (show starRingEnd ℂ ρ ≠ 0 by rwa [map_ne_zero])
    simpa [Complex.conj_conj] using (congrArg (starRingEnd ℂ) h).symm
  · rw [if_neg (by linarith), if_pos hpos]
    exact gvKm_neg_conj hH hρ0

/-- Elementary uniform Lipschitz bound on `Re = 1/2`, `0 ≤ γ ≤ H` for `exp(i γ t) * K(1/2 + i γ)`,
    using `‖1 - e^{-π/H - 2πiγ/H}‖ ≥ 1 - e^{-π/H} ≥ π / (2 H)`. -/
private lemma norm_gvTerm_sub_le {σ H x : ℝ} (hσ1 : 0 < σ) (hσ2 : σ ≤ 2) (hH : 200 ≤ H) (hx : 1 ≤ x)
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
  -- Uniform denominator lower bound on `Re(s) = 1/2`: `‖1 - exp(-2π (1/2 + iγ)/H)‖ ≥ π / (2 H)`
  have hden_ge : ∀ γ : ℝ, Real.pi / (2 * H) ≤
      ‖1 - Complex.exp (-2 * (Real.pi : ℂ) * ((1 / 2 : ℂ) + (γ : ℂ) * I) / (H : ℂ))‖ := fun γ => by
    have hnorm_e : ‖Complex.exp (-2 * (Real.pi : ℂ) * ((1 / 2 : ℂ) + (γ : ℂ) * I) / (H : ℂ))‖ =
        Real.exp (-(Real.pi / H)) := by
      rw [Complex.norm_exp]; congr 1
      have hrew : -2 * (Real.pi : ℂ) * ((1 / 2 : ℂ) + (γ : ℂ) * I) / (H : ℂ) =
          ((-(Real.pi / H) : ℝ) : ℂ) + (((-2 * Real.pi * γ / H : ℝ) : ℂ)) * I := by
        push_cast; field_simp [show (H : ℂ) ≠ 0 by exact_mod_cast hHpos.ne']; ring
      rw [hrew]; simp
    have htri : ‖(1 : ℂ)‖ - ‖Complex.exp (-2 * (Real.pi : ℂ) * ((1 / 2 : ℂ) + (γ : ℂ) * I) / (H : ℂ))‖ ≤
        ‖1 - Complex.exp (-2 * (Real.pi : ℂ) * ((1 / 2 : ℂ) + (γ : ℂ) * I) / (H : ℂ))‖ :=
      norm_sub_norm_le _ _
    rw [norm_one, hnorm_e] at htri
    -- `1 - e^{-u} ≥ u / 2` for `0 < u = π / H ≤ 1`: since `e^u ≥ 1 + u` implies `e^{-u} ≤ 1/(1+u) ≤ 1 - u/2`!
    have hu_pos : 0 < Real.pi / H := by positivity
    have hu_le1 : Real.pi / H ≤ 1 := by rw [div_le_one hHpos]; linarith [Real.pi_lt_d4]
    have hexp_le : Real.exp (-(Real.pi / H)) ≤ 1 - Real.pi / (2 * H) := by
      have h1 : 1 + Real.pi / H ≤ Real.exp (Real.pi / H) := by linarith [Real.add_one_le_exp (Real.pi / H)]
      have hinv : Real.exp (-(Real.pi / H)) ≤ 1 / (1 + Real.pi / H) := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by linarith) h1
      have halg : 1 / (1 + Real.pi / H) ≤ 1 - Real.pi / (2 * H) := by
        rw [div_le_iff₀ (by linarith)]
        have : (1 - Real.pi / (2 * H)) * (1 + Real.pi / H) =
            1 + Real.pi / (2 * H) * (1 - Real.pi / H) := by ring
        nlinarith [Real.pi_pos, div_pos Real.pi_pos hHpos]
      exact hinv.trans halg
    linarith
  -- Helper: apply MVT on `Icc (min γ₁ γ₂) (max γ₁ γ₂)` to `fM` and `fm`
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
  -- Derivative & value bounds for `KM_pos ∘ sLine` on `γ ∈ [0, H]`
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
      calc ‖(((1 - γ / H : ℝ) : ℂ)) + (((1 / (2 * H) : ℝ) : ℂ)) * I‖
          ≤ |1 - γ / H| + |1 / (2 * H)| := hreim
        _ ≤ 1 + 1 / 2 := by
            have hγH : γ / H ≤ 1 := (div_le_one hHpos).mpr hγ.2
            have hγH0 : 0 ≤ γ / H := div_nonneg hγ.1 hHpos.le
            rw [abs_of_nonneg (by linarith), abs_of_pos (by positivity)]
            have : 1 / (2 * H) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            linarith
        _ = 3 / 2 := by norm_num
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
    -- Derivative of `gvKM_pos ∘ sLine` via quotient rule!
    have hfn_eq : (fun r : ℝ => gvKM_pos σ H (sLine r)) = fun r =>
        (2 * (Real.pi : ℂ) / (H : ℂ)) * (1 + I * sLine r / (H : ℂ)) /
          (1 - Complex.exp (-2 * (Real.pi : ℂ) * sLine r / (H : ℂ))) -
        (I / (H : ℂ)) * (bernPos (2 * Real.pi * σ / H) : ℂ) := by
      ext r; exact gvKM_pos_eq_formula hHpos (hsLine_ne0 r)
    have hNum : HasDerivAt (fun r : ℝ => (2 * (Real.pi : ℂ) / (H : ℂ)) * (1 + I * sLine r / (H : ℂ)))
        ((2 * (Real.pi : ℂ) / (H : ℂ)) * (I * I / (H : ℂ))) γ := by
      have h1 : HasDerivAt (fun r : ℝ => 1 + I * sLine r / (H : ℂ)) (I * I / (H : ℂ)) γ :=
        (((hsLine_deriv γ).const_mul I).div_const (H : ℂ)).const_add 1
      exact h1.const_mul _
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
  -- Apply MVT for `M` and `m`!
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

/-- Exact identification and midpoint substitution error between `∑ i ∈ zerosUpTo H` and
    `gvBoxSumM` / `gvBoxSumm` for ANY wide-box list `ValidWideZeroList 0 H boxes`. -/
theorem gv_finite_sum_sub_boxes_le {σ x Tmax : ℝ}
    (hσ1 : 0 < σ) (hσ2 : σ ≤ 2) (hx : 1 ≤ x) (ht : Real.log x ≤ Tmax)
    {H : ℕ} (hH : 200 ≤ (H : ℝ))
    {boxes : List Buthe.ZeroBox} (hval : ValidWideZeroList 0 H boxes) :
    |(∑ i ∈ zerosUpTo (H : ℝ), gvZeroTermM σ (H : ℝ) x (riemannXiZeros i)).re -
      Real.sqrt x * gvBoxSumM σ (H : ℝ) x boxes| ≤
      Real.sqrt x * gvMidErrConst boxes Tmax ∧
    |(∑ i ∈ zerosUpTo (H : ℝ), gvZeroTermm σ (H : ℝ) x (riemannXiZeros i)).re -
      Real.sqrt x * gvBoxSumm σ (H : ℝ) x boxes| ≤
      Real.sqrt x * gvMidErrConst boxes Tmax := by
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
      obtain ⟨hord, hsupp⟩ := riemannXi_mem_support_of_zero hξ0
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
  -- Shared bijection helper for any conjugate-symmetric zero term `T : ℂ → ℂ`
  have hCommon : ∀ (T : ℂ → ℂ) (K : ℂ → ℂ)
      (hT_conj : ∀ ρ : ℂ, ρ ≠ 0 → ρ.im ≠ 0 → T (starRingEnd ℂ ρ) = starRingEnd ℂ (T ρ))
      (hT_pos : ∀ γ : ℝ, 0 < γ →
        (T ((1 / 2 : ℂ) + (γ : ℂ) * I)).re =
          Real.sqrt x * (Complex.exp (((γ * Real.log x : ℝ) : ℂ) * I) * K ((1 / 2 : ℂ) + (γ : ℂ) * I)).re)
      (hLip : ∀ γ₁ γ₂ : ℝ, 0 ≤ γ₁ → γ₁ ≤ (H : ℝ) → 0 ≤ γ₂ → γ₂ ≤ (H : ℝ) →
        ‖Complex.exp (((γ₁ * Real.log x : ℝ) : ℂ) * I) * K ((1 / 2 : ℂ) + (γ₁ : ℂ) * I) -
         Complex.exp (((γ₂ * Real.log x : ℝ) : ℂ) * I) * K ((1 / 2 : ℂ) + (γ₂ : ℂ) * I)‖ ≤
          (10 * Real.log x + 70) * |γ₁ - γ₂|),
      |(∑ i ∈ zerosUpTo (H : ℝ), T (riemannXiZeros i)).re -
        Real.sqrt x * (2 * (boxes.map fun b => (b.multiplicity : ℝ) *
          (Complex.exp (((boxClampedMid (H : ℝ) b * Real.log x : ℝ) : ℂ) * I) *
            K ((1 / 2 : ℂ) + (boxClampedMid (H : ℝ) b : ℂ) * I)).re).sum)| ≤
        Real.sqrt x * gvMidErrConst boxes Tmax := by
    intro T K hT_conj hT_pos hLip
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
        (Real.sqrt x * (10 * Tmax + 70)) * ((b.1.multiplicity : ℝ) * boxHalfWidth b.1) := fun b _ => by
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
      have hL1 := (Complex.abs_re_le_norm _).trans (hLip _ _ hz_pos.le hz_leH hmid_ge0 hmid_leH)
      have hL2 : (10 * Real.log x + 70) * |(zOfBox b.1 b.2).im - boxClampedMid (H : ℝ) b.1| ≤
          (10 * Tmax + 70) * boxHalfWidth b.1 := by
        have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
        exact mul_le_mul (by linarith) hdist (abs_nonneg _) (by linarith)
      calc (b.1.multiplicity : ℝ) * (Real.sqrt x * |((Complex.exp (((((zOfBox b.1 b.2).im * Real.log x : ℝ) : ℂ) * I)) *
              K ((1 / 2 : ℂ) + ((zOfBox b.1 b.2).im : ℂ) * I)) -
              (Complex.exp (((boxClampedMid (H : ℝ) b.1 * Real.log x : ℝ) : ℂ) * I) *
                K ((1 / 2 : ℂ) + (boxClampedMid (H : ℝ) b.1 : ℂ) * I))).re|)
          ≤ (b.1.multiplicity : ℝ) * (Real.sqrt x * ((10 * Tmax + 70) * boxHalfWidth b.1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hL1.trans hL2) (Real.sqrt_nonneg x))
              (Nat.cast_nonneg _)
        _ = (Real.sqrt x * (10 * Tmax + 70)) * ((b.1.multiplicity : ℝ) * boxHalfWidth b.1) := by ring
    have hMapSum : (boxes.map fun b => (b.multiplicity : ℝ) * boxHalfWidth b).sum =
        ∑ b ∈ boxes.toFinset.attach, (b.1.multiplicity : ℝ) * boxHalfWidth b.1 := by
      rw [← List.sum_toFinset _ hnodup, ← Finset.sum_attach]
    calc 2 * ∑ b ∈ boxes.toFinset.attach,
          |(b.1.multiplicity : ℝ) * (T (zOfBox b.1 b.2)).re -
            (b.1.multiplicity : ℝ) * (Real.sqrt x *
              (Complex.exp (((boxClampedMid (H : ℝ) b.1 * Real.log x : ℝ) : ℂ) * I) *
                K ((1 / 2 : ℂ) + (boxClampedMid (H : ℝ) b.1 : ℂ) * I)).re)|
        ≤ 2 * ∑ b ∈ boxes.toFinset.attach,
            (Real.sqrt x * (10 * Tmax + 70)) * ((b.1.multiplicity : ℝ) * boxHalfWidth b.1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by norm_num)
      _ = Real.sqrt x * gvMidErrConst boxes Tmax := by
          rw [← Finset.mul_sum, ← hMapSum]; unfold gvMidErrConst; ring
  have hexp_half : ∀ γ : ℝ, Complex.exp (((1 / 2 : ℂ) + (γ : ℂ) * I) * (Real.log x : ℂ)) =
      (Real.sqrt x : ℂ) * Complex.exp (((γ * Real.log x : ℝ) : ℂ) * I) := fun γ => by
    have hsq : Complex.exp (((1 / 2 : ℂ) * (Real.log x : ℂ))) = (Real.sqrt x : ℂ) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hxPos, Complex.ofReal_exp]
      congr 1; push_cast; ring
    rw [← hsq, ← Complex.exp_add]; congr 1; push_cast; ring
  constructor
  · exact hCommon (gvZeroTermM σ (H : ℝ) x) (gvKM_pos σ (H : ℝ))
      (fun ρ h0 hi => gvZeroTermM_conj hHpos h0 hi)
      (fun γ hγ => by
        unfold gvZeroTermM; simp only [Complex.add_im, Complex.div_ofNat_im, Complex.one_im,
          zero_div, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
          Complex.I_re, mul_zero, add_zero, zero_add, hγ, ↓reduceIte, hexp_half, mul_assoc]
        simp [Complex.mul_re])
      (fun γ₁ γ₂ h1 h1H h2 h2H => (norm_gvTerm_sub_le hσ1 hσ2 hH hx h1 h1H h2 h2H).1)
  · exact hCommon (gvZeroTermm σ (H : ℝ) x) (gvKm_pos σ (H : ℝ))
      (fun ρ h0 hi => gvZeroTermm_conj hHpos h0 hi)
      (fun γ hγ => by
        unfold gvZeroTermm; simp only [Complex.add_im, Complex.div_ofNat_im, Complex.one_im,
          zero_div, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
          Complex.I_re, mul_zero, add_zero, zero_add, hγ, ↓reduceIte, hexp_half, mul_assoc]
        simp [Complex.mul_re])
      (fun γ₁ γ₂ h1 h1H h2 h2H => (norm_gvTerm_sub_le hσ1 hσ2 hH hx h1 h1H h2 h2H).2)

/-- **Master Zero-Tail Bandlimited Stage-3 Theorem (Chirre–Helfgott / Graham–Vaaler under OpenAI Family 384)**:
    Given ANY wide-box isolation list `ValidWideZeroList 0 H boxes` (`H ≥ 200`) and any `3 ≤ lo`,
    proves `Buthe.PsiBoundOn lo hi` with **ZERO zero-sum tail above `H`** and main-term shift
    `√x * (bernPos (2π / H) - 1) ≈ π √x / H` (`0.3154 √x` at `x = 10¹⁹, H = 3.15 × 10¹⁰`,
    giving **`4.7×` more headroom** than Hann + Abel!). -/
theorem psiBoundOn_of_validWideZeroList_bandlimited_OAI_RH
    {H : ℕ} (hH : 200 ≤ (H : ℝ))
    {boxes : List Buthe.ZeroBox} (hval : ValidWideZeroList 0 H boxes)
    {lo hi : ℕ} (hlo : 3 ≤ lo)
    (hBound : ∀ x : ℝ, (lo : ℝ) < x → x ≤ (hi : ℝ) →
      let σ := 1 + 1 / Real.log x
      let Tmax := Real.log (hi : ℝ)
      let err := gvMidErrConst boxes Tmax + gvErrConst σ (H : ℝ) x / Real.sqrt x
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
  obtain ⟨hMid_M, hMid_m⟩ := gv_finite_sum_sub_boxes_le (by linarith) hσ2 (by linarith) ht_le hH hval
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
          (gvMidErrConst boxes (Real.log (hi : ℝ)) + gvErrConst σ (H : ℝ) x / Real.sqrt x)) =
        x * (1 - bernNeg (2 * Real.pi / (H : ℝ))) + Real.sqrt x * gvBoxSumm σ (H : ℝ) x boxes +
          Real.sqrt x * gvMidErrConst boxes (Real.log (hi : ℝ)) + gvErrConst σ (H : ℝ) x := by
      calc Real.sqrt x * (Real.sqrt x * (1 - bernNeg (2 * Real.pi / (H : ℝ))) +
              gvBoxSumm σ (H : ℝ) x boxes +
              (gvMidErrConst boxes (Real.log (hi : ℝ)) + gvErrConst σ (H : ℝ) x / Real.sqrt x))
          = (Real.sqrt x * Real.sqrt x) * (1 - bernNeg (2 * Real.pi / (H : ℝ))) +
              Real.sqrt x * gvBoxSumm σ (H : ℝ) x boxes +
              Real.sqrt x * gvMidErrConst boxes (Real.log (hi : ℝ)) +
              Real.sqrt x * (gvErrConst σ (H : ℝ) x / Real.sqrt x) := by ring
        _ = _ := by rw [hsq_sq, hmul_err]
    rw [hlhs] at hdn_mul
    linarith [(abs_le.mp hRe_m).1, (abs_le.mp hMid_m).2, hSandLo, hdn_mul]
  · have hup_mul := mul_le_mul_of_nonneg_left hUp hsq_pos.le
    have hlhs : Real.sqrt x * (Real.sqrt x * (bernPos (2 * Real.pi / (H : ℝ)) - 1) -
          gvBoxSumM σ (H : ℝ) x boxes +
          (gvMidErrConst boxes (Real.log (hi : ℝ)) + gvErrConst σ (H : ℝ) x / Real.sqrt x)) =
        x * (bernPos (2 * Real.pi / (H : ℝ)) - 1) - Real.sqrt x * gvBoxSumM σ (H : ℝ) x boxes +
          Real.sqrt x * gvMidErrConst boxes (Real.log (hi : ℝ)) + gvErrConst σ (H : ℝ) x := by
      calc Real.sqrt x * (Real.sqrt x * (bernPos (2 * Real.pi / (H : ℝ)) - 1) -
              gvBoxSumM σ (H : ℝ) x boxes +
              (gvMidErrConst boxes (Real.log (hi : ℝ)) + gvErrConst σ (H : ℝ) x / Real.sqrt x))
          = (Real.sqrt x * Real.sqrt x) * (bernPos (2 * Real.pi / (H : ℝ)) - 1) -
              Real.sqrt x * gvBoxSumM σ (H : ℝ) x boxes +
              Real.sqrt x * gvMidErrConst boxes (Real.log (hi : ℝ)) +
              Real.sqrt x * (gvErrConst σ (H : ℝ) x / Real.sqrt x) := by ring
        _ = _ := by rw [hsq_sq, hmul_err]
    rw [hlhs] at hup_mul
    linarith [(abs_le.mp hRe_M).2, (abs_le.mp hMid_M).1, hSandHi, hup_mul]

/-- Specialization of `psiBoundOn_of_validWideZeroList_bandlimited_OAI_RH` to `Buthe.ValidZeroList`. -/
theorem psiBoundOn_of_validZeroList_bandlimited_OAI_RH
    {H : ℕ} (hH : 200 ≤ (H : ℝ))
    {boxes : List Buthe.ZeroBox} (hval : Buthe.ValidZeroList 0 H boxes)
    {lo hi : ℕ} (hlo : 3 ≤ lo)
    (hBound : ∀ x : ℝ, (lo : ℝ) < x → x ≤ (hi : ℝ) →
      let σ := 1 + 1 / Real.log x
      let Tmax := Real.log (hi : ℝ)
      let err := gvMidErrConst boxes Tmax + gvErrConst σ (H : ℝ) x / Real.sqrt x
      Real.sqrt x * (bernPos (2 * Real.pi / (H : ℝ)) - 1) -
          gvBoxSumM σ (H : ℝ) x boxes + err ≤ 47 / 50 ∧
      Real.sqrt x * (1 - bernNeg (2 * Real.pi / (H : ℝ))) +
          gvBoxSumm σ (H : ℝ) x boxes + err ≤ 47 / 50) :
    Buthe.PsiBoundOn lo hi :=
  psiBoundOn_of_validWideZeroList_bandlimited_OAI_RH hH (ValidWideZeroList.of_validZeroList hval) hlo hBound

end
end Buthe.Opt.Stage3BandlimitedMain
