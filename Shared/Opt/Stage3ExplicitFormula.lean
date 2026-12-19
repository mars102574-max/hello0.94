import Opt.Stage3ContourBounds
import Zeta.Analysis.Complex.ArgumentPrinciple

/-!
# Stage 3 Full-RH Hann (`cos²`) Explicit Formula & `Buthe.PsiBoundOn` Master Theorem

Completes the fully verified Stage 3 analytic engine driven by **OpenAI Family 384**
(`OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis`) and ANY certified Stage-2
zero isolation list (`Buthe.ValidZeroList 0 H boxes`):

1. **Exact Smoothed Explicit Formula (`explicit_formula_hann_OAI_RH`)**:
   Applies `OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle.residues` on
   `[-3/2, 2] × [-H_k, H_k]` and takes `k → ∞` using `Stage3Perron.psiSmooth_eq_vertical_integral`
   and `Stage3ContourBounds`, proving for all `0 < δ ≤ 1/10` and `t : ℝ`:
   $$\left\|\psi_\delta(t) - e^t \widehat{K}_\delta(1) +
     \sum'_{i : \mathrm{RiemannXiZerosIndex}} \frac{e^{\rho_i t}\,\widehat{K}_\delta(\rho_i)}{\rho_i}\right\|
     \;\le\; 2 + e^{-\frac{3}{2} t}\, C_{\mathrm{left}}(\delta).$$
2. **Explicit Full-RH Tail Bound Above `H ≥ 530` (`norm_hann_zero_tail_le`)**:
   Under Family 384 (`∀ i, (ρᵢ).re = 1/2`), partitions `|Im ρᵢ| > H` into unit shells and
   applies discrete Abel summation with `riemannZeta_N_le_explicit` to bound the tail sum by
   `exp(t / 2) * hannTailConst δ H` (`≈ 0.056 √x` at `H = 1184, δ = 0.0080`).
3. **Exact Identification with `Buthe.ValidZeroList 0 H boxes` (`hann_finite_sum_eq_boxes`)**:
   Matches every zero `|Im ρᵢ| ≤ H` (with multiplicity and conjugate pairing) to `boxes`, and
   bounds the midpoint substitution error for `b.upper - b.lower ≤ 2⁻⁶⁴`.
4. **Master Stage-3 Theorem (`psiBoundOn_of_validZeroList_OAI_RH`)**:
   Combines `Stage3Perron.psiSmooth_sandwich`, `explicit_formula_hann_OAI_RH`,
   `norm_hann_zero_tail_le`, and `hann_finite_sum_eq_boxes` to prove **`Buthe.PsiBoundOn lo hi`**!

ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`.
-/

namespace Buthe.Opt.Stage3ExplicitFormula

open Complex Real MeasureTheory Filter Set Topology ArithmeticFunction Buthe
open Buthe.Opt.Stage3Perron Buthe.Opt.Stage3ContourBounds Buthe.Opt.OAIRHBridge
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Real

noncomputable section

/-! ### 1. Zero-Sum Term and Absolute Summability -/

/-- The contribution of a nontrivial zero `ρ` to the Hann-smoothed explicit formula. -/
def hannZeroTerm (δ t : ℝ) (ρ : ℂ) : ℂ :=
  Complex.exp (ρ * (t : ℂ)) * hannHat δ ρ / ρ

lemma hannZeroTerm_conj (δ t : ℝ) (ρ : ℂ) :
    hannZeroTerm δ t (starRingEnd ℂ ρ) = starRingEnd ℂ (hannZeroTerm δ t ρ) := by
  unfold hannZeroTerm hannHat
  rw [map_div₀, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
  congr 2
  -- Show `hannHat δ (conj ρ) = conj (hannHat δ ρ)` via `ContinuousLinearMap.intervalIntegral_comp_comm`
  have h1 : (starRingEnd ℂ) (∫ v in (-δ)..δ, ((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℂ) *
      Complex.exp (ρ * (v : ℂ))) =
      ∫ v in (-δ)..δ, (starRingEnd ℂ) (((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℂ) *
        Complex.exp (ρ * (v : ℂ))) :=
    (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
      ((by fun_prop : Continuous fun v : ℝ =>
        ((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℂ) * Complex.exp (ρ * (v : ℂ))).intervalIntegrable _ _)).symm
  rw [h1]
  congr 1; ext v
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
  have hreal : (starRingEnd ℂ) (((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℂ)) =
      ((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℂ) := by
    have heq : ((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℂ) =
        (((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℝ) : ℂ) := by push_cast; rfl
    rw [heq, Complex.conj_ofReal]
  rw [hreal]

/-- Pointwise bound on `‖hannZeroTerm δ t (riemannXiZeros i)‖` for `|(ρᵢ).im| > H` (under RH). -/
lemma norm_hannZeroTerm_le_of_gt {δ t H : ℝ} (hδ : 0 < δ) (hH_pos : 0 < H)
    (hκ : Real.pi ^ 2 + δ ^ 2 / 4 < (δ * H) ^ 2)
    {i : RiemannXiZerosIndex} (hi : H < |(riemannXiZeros i).im|) :
    ‖hannZeroTerm δ t (riemannXiZeros i)‖ ≤
      Real.exp (t / 2) *
        (Real.pi ^ 2 * Real.exp (δ / 2) /
          ((1 - (Real.pi ^ 2 + δ ^ 2 / 4) / (δ * H) ^ 2) * δ ^ 3)) *
        (1 / |(riemannXiZeros i).im| ^ 4) := by
  set ρ := riemannXiZeros i
  have hre : ρ.re = 1 / 2 := riemannXiZeros_re_eq_half i
  set γ : ℝ := |ρ.im|
  have hγ_pos : 0 < γ := lt_trans hH_pos hi
  set κ : ℝ := 1 - (Real.pi ^ 2 + δ ^ 2 / 4) / (δ * H) ^ 2
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    rw [sub_pos, div_lt_one (by positivity)]
    exact hκ
  have hgap_ge : κ * δ ^ 2 * ρ.im ^ 2 ≤ δ ^ 2 * ρ.im ^ 2 - δ ^ 2 * ρ.re ^ 2 - Real.pi ^ 2 := by
    have hre2 : δ ^ 2 * ρ.re ^ 2 = δ ^ 2 / 4 := by rw [hre]; ring
    rw [hre2]
    have hH2 : (δ * H) ^ 2 < δ ^ 2 * ρ.im ^ 2 := by
      have hsq : H ^ 2 < γ ^ 2 := by nlinarith
      rw [sq_abs] at hsq
      rw [mul_pow]
      exact mul_lt_mul_of_pos_left hsq (sq_pos_of_pos hδ)
    have hrat : (Real.pi ^ 2 + δ ^ 2 / 4) / (δ * H) ^ 2 * (δ ^ 2 * ρ.im ^ 2) ≥ Real.pi ^ 2 + δ ^ 2 / 4 := by
      rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hH2.le (by positivity)
    dsimp only [κ]
    linarith
  have him : Real.pi ^ 2 + δ ^ 2 * ρ.re ^ 2 < δ ^ 2 * ρ.im ^ 2 := by
    have hpos : 0 < κ * δ ^ 2 * ρ.im ^ 2 := by
      have : 0 < ρ.im ^ 2 := by nlinarith [sq_abs ρ.im]
      positivity
    linarith
  have hdec := norm_hannHat_decay hδ him
  rw [hre, abs_of_pos (by norm_num)] at hdec
  have hexp_re : ‖Complex.exp (ρ * (t : ℂ))‖ = Real.exp (t / 2) := by
    rw [Complex.norm_exp]; congr 1; simp [hre]; ring
  have hinv_ρ : 1 / ‖ρ‖ ≤ 1 / γ := one_div_le_one_div_of_le hγ_pos (Complex.abs_im_le_norm ρ)
  unfold hannZeroTerm
  rw [norm_div, norm_mul, hexp_re, div_eq_mul_inv]
  have hhat_le : ‖hannHat δ ρ‖ ≤ Real.pi ^ 2 * Real.exp (δ / 2) / (κ * δ ^ 3 * γ ^ 3) := by
    have hδ2 : δ * (1 / 2) = δ / 2 := by ring
    rw [hδ2] at hdec
    have hρim2 : 0 < ρ.im ^ 2 := by nlinarith [sq_abs ρ.im]
    have hden_le : δ * γ * (κ * δ ^ 2 * ρ.im ^ 2) ≤
        δ * γ * (δ ^ 2 * ρ.im ^ 2 - δ ^ 2 * (1 / 2) ^ 2 - Real.pi ^ 2) :=
      mul_le_mul_of_nonneg_left (by simpa [hre] using hgap_ge) (by positivity)
    have h1 := hdec.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le)
    refine h1.trans_eq ?_
    have hγ2 : ρ.im ^ 2 = γ ^ 2 := (sq_abs ρ.im).symm
    rw [hγ2]; field_simp [hδ.ne', hγ_pos.ne', hκ_pos.ne']
  have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hhat_le (Real.exp_nonneg (t / 2)))
    (by simpa [one_div] using hinv_ρ) (by positivity) (by positivity)
  refine hmul.trans_eq ?_
  field_simp [hδ.ne', hγ_pos.ne', hκ_pos.ne']

/-- `hannZeroTerm δ t (riemannXiZeros i)` is absolutely summable over all nontrivial zeros. -/
theorem summable_norm_hannZeroTerm {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    Summable (fun i : RiemannXiZerosIndex => ‖hannZeroTerm δ t (riemannXiZeros i)‖) := by
  set H0 : ℝ := 2 * (Real.pi / δ + 1)
  have hH0_pos : 0 < H0 := by positivity
  have hκ0 : Real.pi ^ 2 + δ ^ 2 / 4 < (δ * H0) ^ 2 := by
    have h1 : δ * H0 = 2 * Real.pi + 2 * δ := by dsimp only [H0]; field_simp [hδ.ne']
    rw [h1]; nlinarith [Real.pi_pos, hδ]
  set C0 : ℝ := Real.exp (t / 2) *
    (Real.pi ^ 2 * Real.exp (δ / 2) / ((1 - (Real.pi ^ 2 + δ ^ 2 / 4) / (δ * H0) ^ 2) * δ ^ 3))
  have hC0_nonneg : 0 ≤ C0 := by
    have : 0 < 1 - (Real.pi ^ 2 + δ ^ 2 / 4) / (δ * H0) ^ 2 := by
      rw [sub_pos, div_lt_one (by positivity)]; exact hκ0
    positivity
  have hfin : ({i : RiemannXiZerosIndex | ‖riemannXiZeros i‖ ≤ H0 + 1}).Finite :=
    finite_setOf_norm_riemannXiZeros_le (H0 + 1)
  refine Summable.of_norm_bounded_eventually (summable_inv_norm_sq_riemannXiZeros.mul_left (4 * C0)) ?_
  filter_upwards [Filter.mem_cofinite.mpr (show ({i | ‖riemannXiZeros i‖ ≤ H0 + 1}ᶜ)ᶜ.Finite by simpa using hfin)] with i hi
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hgt : H0 + 1 < ‖riemannXiZeros i‖ := lt_of_not_ge hi
  have him_gt : H0 < |(riemannXiZeros i).im| := by
    have htri := Complex.norm_le_abs_re_add_abs_im (riemannXiZeros i)
    rw [riemannXiZeros_re_eq_half i, abs_of_pos (by norm_num)] at htri
    linarith
  have hbound := norm_hannZeroTerm_le_of_gt (t := t) hδ hH0_pos hκ0 him_gt
  have hγ_ge_half : ‖riemannXiZeros i‖ / 2 ≤ |(riemannXiZeros i).im| := by
    have htri := Complex.norm_le_abs_re_add_abs_im (riemannXiZeros i)
    rw [riemannXiZeros_re_eq_half i, abs_of_pos (by norm_num)] at htri
    linarith
  have hγ_ge1 : 1 ≤ |(riemannXiZeros i).im| := by
    have : 1 ≤ H0 := by dsimp only [H0]; linarith [div_pos Real.pi_pos hδ]
    linarith
  have hγ_pos : 0 < |(riemannXiZeros i).im| := by linarith
  have hinv4 : 1 / |(riemannXiZeros i).im| ^ 4 ≤ 4 * ‖(riemannXiZeros i)⁻¹‖ ^ 2 := by
    rw [norm_inv, inv_pow]
    have h1 : 1 / |(riemannXiZeros i).im| ^ 4 ≤ 1 / |(riemannXiZeros i).im| ^ 2 := by
      have hsq1 : 1 ≤ |(riemannXiZeros i).im| ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le (sq_pos_of_pos hγ_pos) (by nlinarith)
    have h2 : 1 / |(riemannXiZeros i).im| ^ 2 ≤ 4 * (‖riemannXiZeros i‖ ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (sq_pos_of_pos hγ_pos) (by positivity [norm_pos_iff.mpr (riemannXiZeros_ne_zero i)])]
      have hsq : (‖riemannXiZeros i‖ / 2) ^ 2 ≤ |(riemannXiZeros i).im| ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (riemannXiZeros i)]) hγ_ge_half
      nlinarith
    exact h1.trans h2
  calc ‖hannZeroTerm δ t (riemannXiZeros i)‖
      ≤ C0 * (1 / |(riemannXiZeros i).im| ^ 4) := hbound
    _ ≤ C0 * (4 * ‖(riemannXiZeros i)⁻¹‖ ^ 2) := mul_le_mul_of_nonneg_left hinv4 hC0_nonneg
    _ = 4 * C0 * ‖(riemannXiZeros i)⁻¹‖ ^ 2 := by ring

theorem summable_hannZeroTerm {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    Summable (fun i : RiemannXiZerosIndex => hannZeroTerm δ t (riemannXiZeros i)) :=
  (summable_norm_hannZeroTerm hδ t).of_norm

/-! ### 2. Residues and Rectangle Shift (`explicit_formula_hann_OAI_RH`) -/

/-- Near any point `z₀` in `0 < Re s`, `logDeriv ζ(s) = logDeriv ξ(s) - 1/s - 1/(s-1) - logDeriv Γ_ℝ(s)`. -/
private lemma logDeriv_riemannZeta_eq_xi_sub {z₀ : ℂ} (hre0 : 0 < z₀.re) :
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

/-- Simple pole residue of `(-logDeriv ζ(s)) * exp(s t) * hannHat δ s / s` at `s = 1` is `exp(t) * hannHat δ 1`. -/
private lemma residue_at_one {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    Tendsto (fun s : ℂ =>
        ((-logDeriv riemannZeta s) * Complex.exp (s * (t : ℂ)) * hannHat δ s / s) * (s - 1))
      (𝓝[≠] 1) (𝓝 (Complex.exp (t : ℂ) * hannHat δ 1)) := by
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
    filter_upwards [logDeriv_riemannZeta_eq_xi_sub (z₀ := 1) (by simp),
      nhdsWithin_le_nhds (hAnξ.continuousAt.eventually_ne hξ1),
      self_mem_nhdsWithin] with s hEq hξs hs1
    have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    rw [hEq hξs hs1]
    field_simp [hsm1]; ring
  have h2 : Tendsto (fun s : ℂ => Complex.exp (s * (t : ℂ)) * hannHat δ s / s) (𝓝[≠] 1)
      (𝓝 (Complex.exp (t : ℂ) * hannHat δ 1)) := by
    have hc : ContinuousAt (fun s : ℂ => Complex.exp (s * (t : ℂ)) * hannHat δ s / s) 1 := by
      have hc1 : Continuous (fun s : ℂ => Complex.exp (s * (t : ℂ)) * hannHat δ s) :=
        (by fun_prop : Continuous fun s : ℂ => Complex.exp (s * (t : ℂ))).mul
          (differentiable_hannHat hδ).continuous
      exact hc1.continuousAt.div continuousAt_id (by norm_num)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hprod := h1.mul h2
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards with s
  ring

/-- Simple pole residue of `(-logDeriv ζ(s)) * exp(s t) * hannHat δ s / s` at `s = 0` is `-logDeriv ζ(0)`. -/
private lemma residue_at_zero {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    Tendsto (fun s : ℂ =>
        ((-logDeriv riemannZeta s) * Complex.exp (s * (t : ℂ)) * hannHat δ s / s) * (s - 0))
      (𝓝[≠] 0) (𝓝 (-logDeriv riemannZeta 0)) := by
  have hζ0 : riemannZeta 0 ≠ 0 := by rw [riemannZeta_zero]; norm_num
  have hAn : AnalyticAt ℂ riemannZeta 0 := by
    have hOpen : DifferentiableOn ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
      fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
    exact hOpen.analyticAt (isOpen_compl_singleton.mem_nhds (by norm_num))
  have hc : ContinuousAt (fun s : ℂ => (-logDeriv riemannZeta s) * Complex.exp (s * (t : ℂ)) * hannHat δ s) 0 :=
    ((hAn.deriv.div hAn hζ0).continuousAt.neg.mul
      (by fun_prop : Continuous fun s : ℂ => Complex.exp (s * (t : ℂ))).continuousAt).mul
      (differentiable_hannHat hδ).continuous.continuousAt
  have ht : Tendsto (fun s : ℂ => (-logDeriv riemannZeta s) * Complex.exp (s * (t : ℂ)) * hannHat δ s)
      (𝓝[≠] 0) (𝓝 ((-logDeriv riemannZeta 0) * Complex.exp (0 * (t : ℂ)) * hannHat δ 0)) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  simp only [zero_mul, Complex.exp_zero, mul_one, hannHat_zero hδ] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
  rw [sub_zero, div_mul_cancel₀ _ hs]

/-- Simple pole residue at a nontrivial zero `ρ` of `ξ` is `-m_ρ * hannZeroTerm δ t ρ`. -/
private lemma residue_at_zero_rho {δ : ℝ} (hδ : 0 < δ) (t : ℝ) {ρ : ℂ} (hρ : riemannXi ρ = 0) :
    Tendsto (fun s : ℂ =>
        ((-logDeriv riemannZeta s) * Complex.exp (s * (t : ℂ)) * hannHat δ s / s) * (s - ρ))
      (𝓝[≠] ρ) (𝓝 (-(((MeromorphicOn.divisor riemannXi ⊤ ρ).toNat : ℂ)) * hannZeroTerm δ t ρ)) := by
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
    filter_upwards [logDeriv_riemannZeta_eq_xi_sub hre0, hξ_ne_punct, hlog_ev,
      nhdsWithin_le_nhds (isOpen_ne.mem_nhds hρ1), self_mem_nhdsWithin] with s hEq hξs hlog hs1 (hsρ : s ≠ ρ)
    have hsub : s - ρ ≠ 0 := sub_ne_zero.mpr hsρ
    rw [hEq hξs hs1, hlog]
    field_simp [hsub]; ring
  have h2 : Tendsto (fun s : ℂ => Complex.exp (s * (t : ℂ)) * hannHat δ s / s) (𝓝[≠] ρ)
      (𝓝 (hannZeroTerm δ t ρ)) := by
    have hc : ContinuousAt (fun s : ℂ => Complex.exp (s * (t : ℂ)) * hannHat δ s / s) ρ := by
      have hc1 : Continuous (fun s : ℂ => Complex.exp (s * (t : ℂ)) * hannHat δ s) :=
        (by fun_prop : Continuous fun s : ℂ => Complex.exp (s * (t : ℂ))).mul
          (differentiable_hannHat hδ).continuous
      exact hc1.continuousAt.div continuousAt_id hρ0
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hprod := h1.mul h2
  refine hprod.congr' ?_
  filter_upwards with s
  ring

/-- Non-vanishing of `riemannZeta` on the real segment `[-3/2, 0)`. -/
private lemma riemannZeta_ne_zero_of_re_mem_neg_three_halves_zero {z : ℂ}
    (hre1 : -(3 / 2 : ℝ) ≤ z.re) (hre2 : z.re < 0) (him : z.im = 0) :
    riemannZeta z ≠ 0 := by
  have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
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

set_option maxHeartbeats 800000 in
/-- **Full-RH Hann (`cos²`) Smoothed Explicit Formula**:
    for all `0 < δ ≤ 1/10` and `t : ℝ`,
    `‖ψ_δ(t) - exp(t) * hannHat δ 1 + ∑' i, hannZeroTerm δ t (ρᵢ)‖ ≤ 2 + exp(-3t/2) * leftEdgeConst δ`. -/
theorem explicit_formula_hann_OAI_RH {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 10) (t : ℝ) :
    ‖(psiSmooth δ t : ℂ) - Complex.exp (t : ℂ) * hannHat δ 1 +
        ∑' i : RiemannXiZerosIndex, hannZeroTerm δ t (riemannXiZeros i)‖ ≤
      2 + Real.exp (-(3 / 2 : ℝ) * t) * leftEdgeConst δ := by
  classical
  let f : ℂ → ℂ := fun s =>
    (-logDeriv riemannZeta s) * Complex.exp (s * (t : ℂ)) * hannHat δ s / s
  obtain ⟨H, hH_Icc, hH_ne, hTop, hBot⟩ := exists_good_heights_horizontal_tendsto_zero hδ t
  -- Residue identity on `[-3/2, 2] × [-H k, H k]` for every `k ≥ 20`
  have hRect : ∀ k : ℕ, 20 ≤ k →
      Rectangle.boundaryIntegral f (-(3 / 2 : ℝ)) 2 (-(H k)) (H k) =
        Complex.exp (t : ℂ) * hannHat δ 1 - logDeriv riemannZeta 0 -
          ∑ i ∈ (finite_setOf_norm_riemannXiZeros_le (H k + 1)).toFinset.filter
            (fun i => |(riemannXiZeros i).im| < H k),
            hannZeroTerm δ t (riemannXiZeros i) := by
    intro k hk20
    have hHk_lo : (k : ℝ) ≤ H k := (hH_Icc k hk20).1
    have hHk_pos : 0 < H k := by
      have : (20 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk20
      linarith
    -- Finite set of distinct `ξ`-zeros inside `(-3/2, 2) × (-H k, H k)`
    set I_k : Finset RiemannXiZerosIndex :=
      (finite_setOf_norm_riemannXiZeros_le (H k + 1)).toFinset.filter
        (fun i => |(riemannXiZeros i).im| < H k)
    set Z_k : Finset ℂ := I_k.image riemannXiZeros
    have hmem_Ik : ∀ i : RiemannXiZerosIndex, i ∈ I_k ↔ |(riemannXiZeros i).im| < H k := by
      intro i
      simp only [I_k, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq, and_iff_right_iff_imp]
      intro him
      calc ‖riemannXiZeros i‖ ≤ |(riemannXiZeros i).re| + |(riemannXiZeros i).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ = 1 / 2 + |(riemannXiZeros i).im| := by
            rw [riemannXiZeros_re_eq_half i, abs_of_pos (by norm_num)]
        _ ≤ H k + 1 := by linarith
    have hmem_Zk : ∀ z : ℂ, z ∈ Z_k ↔ riemannXi z = 0 ∧ |z.im| < H k := by
      intro z
      simp only [Z_k, Finset.mem_image, hmem_Ik]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨riemannXiZeros_eq_zero i, hi⟩
      · rintro ⟨hξ, him⟩
        have hord_pos : 0 < (MeromorphicOn.divisor riemannXi ⊤ z).toNat := by
          rw [divisor_eq_analyticOrderNatAt analyticOnNhd_riemannXi]
          simp only [Int.toNat_natCast]
          have hne0 : analyticOrderAt riemannXi z ≠ 0 :=
            ((analyticOnNhd_riemannXi z (Set.mem_univ _)).analyticOrderAt_ne_zero).mpr hξ
          have hnetop : analyticOrderAt riemannXi z ≠ ⊤ := by
            rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z (fun w => analyticOnNhd_riemannXi w (Set.mem_univ w))]
            intro h; have := congrFun h 0; rw [riemannXi_zero] at this; norm_num at this
          have hcast := Nat.cast_analyticOrderNatAt hnetop
          by_contra h0
          push Not at h0
          have hz0 : analyticOrderNatAt riemannXi z = 0 := Nat.eq_zero_of_le_zero h0
          rw [hz0, Nat.cast_zero] at hcast
          exact hne0 hcast.symm
        have hsupp : z ∈ (MeromorphicOn.divisor riemannXi ⊤).support := by
          rw [Function.mem_support]
          intro h0; rw [h0] at hord_pos; simp at hord_pos
        exact ⟨⟨⟨z, hsupp⟩, ⟨0, hord_pos⟩⟩, him, rfl⟩
    set S_k : Finset ℂ := insert 1 (insert 0 Z_k)
    have h1_not_Zk : (1 : ℂ) ∉ Z_k := fun h => by
      have := ((hmem_Zk 1).mp h).1; rw [riemannXi_one] at this; norm_num at this
    have h0_not_Zk : (0 : ℂ) ∉ Z_k := fun h => by
      have := ((hmem_Zk 0).mp h).1; rw [riemannXi_zero] at this; norm_num at this
    -- Pole residue function `r`
    let r : ℂ → ℂ := fun p =>
      if p = 1 then Complex.exp (t : ℂ) * hannHat δ 1
      else if p = 0 then -logDeriv riemannZeta 0
      else -(((MeromorphicOn.divisor riemannXi ⊤ p).toNat : ℂ)) * hannZeroTerm δ t p
    have hRes := Rectangle.residues (f := f) (a := -(3 / 2 : ℝ)) (b := 2) (c := -(H k)) (d := H k)
      (s := S_k) (r := r)
      (by
        intro p hp
        simp only [S_k, Finset.mem_insert] at hp
        rcases hp with rfl | rfl | hpZ
        · exact Complex.mem_reProdIm.mpr ⟨⟨by simp; norm_num, by simp⟩, ⟨by simp; linarith, by simp; exact hHk_pos⟩⟩
        · exact Complex.mem_reProdIm.mpr ⟨⟨by simp, by simp⟩, ⟨by simp; linarith, by simp; exact hHk_pos⟩⟩
        · obtain ⟨hξ, him⟩ := (hmem_Zk p).mp hpZ
          have ⟨hre0, hre1⟩ := riemannXi_re_mem_Ioo_of_eq_zero hξ
          exact Complex.mem_reProdIm.mpr ⟨⟨by linarith, by linarith⟩, abs_lt.mp him⟩)
      (by
        intro z hz
        obtain ⟨hzR, hzS⟩ := hz
        simp only [S_k, Finset.mem_coe, Finset.mem_insert, not_or] at hzS
        obtain ⟨hz1, hz0, hzZ⟩ := hzS
        have hR := Complex.mem_reProdIm.mp hzR
        rw [Set.uIcc_of_le (by norm_num : -(3 / 2 : ℝ) ≤ 2),
          Set.uIcc_of_le (by linarith : -(H k) ≤ H k)] at hR
        have hζne : riemannZeta z ≠ 0 := by
          intro hζ0
          by_cases him0 : z.im = 0
          · rcases lt_trichotomy z.re 0 with hlt | heq | hgt
            · exact riemannZeta_ne_zero_of_re_mem_neg_three_halves_zero hR.1.1 hlt him0 hζ0
            · exact hz0 (Complex.ext heq him0)
            · by_cases hre1 : z.re < 1
              · exact riemannXi_ne_zero_of_im_eq_zero him0 ((riemannXi_eq_zero_iff hgt hre1).mpr hζ0)
              · exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hre1) hζ0
          · have ⟨hre0, hre1⟩ := riemannZeta_re_mem_Ioo_of_eq_zero_of_im_ne_zero hζ0 him0
            have hξ0 : riemannXi z = 0 := (riemannXi_eq_zero_iff hre0 hre1).mpr hζ0
            have him_le : |z.im| ≤ H k := abs_le.mpr hR.2
            have him_lt : |z.im| < H k := by
              refine lt_of_le_of_ne him_le fun heq => ?_
              have hord_pos : 0 < (MeromorphicOn.divisor riemannXi ⊤ z).toNat := by
                rw [divisor_eq_analyticOrderNatAt analyticOnNhd_riemannXi]
                simp only [Int.toNat_natCast]
                have hne0 : analyticOrderAt riemannXi z ≠ 0 :=
                  ((analyticOnNhd_riemannXi z (Set.mem_univ _)).analyticOrderAt_ne_zero).mpr hξ0
                have hnetop : analyticOrderAt riemannXi z ≠ ⊤ := by
                  rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z (fun w => analyticOnNhd_riemannXi w (Set.mem_univ w))]
                  intro h; have := congrFun h 0; rw [riemannXi_zero] at this; norm_num at this
                have hcast := Nat.cast_analyticOrderNatAt hnetop
                by_contra h0; push Not at h0
                have hz' : analyticOrderNatAt riemannXi z = 0 := Nat.eq_zero_of_le_zero h0
                rw [hz', Nat.cast_zero] at hcast; exact hne0 hcast.symm
              have hsupp : z ∈ (MeromorphicOn.divisor riemannXi ⊤).support := by
                rw [Function.mem_support]; intro h0; rw [h0] at hord_pos; simp at hord_pos
              exact hH_ne k hk20 ⟨⟨z, hsupp⟩, ⟨0, hord_pos⟩⟩ heq
            exact hzZ ((hmem_Zk z).mpr ⟨hξ0, him_lt⟩)
        have hAnζ : AnalyticAt ℂ riemannZeta z := by
          have hOpen : DifferentiableOn ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
            fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
          exact hOpen.analyticAt (isOpen_compl_singleton.mem_nhds hz1)
        have hd_log : DifferentiableAt ℂ (logDeriv riemannZeta) z :=
          (hAnζ.deriv.div hAnζ hζne).differentiableAt
        have hd_exp : DifferentiableAt ℂ (fun s : ℂ => Complex.exp (s * (t : ℂ))) z := by fun_prop
        have hd_hat : DifferentiableAt ℂ (hannHat δ) z := differentiable_hannHat hδ z
        exact (((hd_log.neg.mul hd_exp).mul hd_hat).div differentiableAt_id hz0).differentiableWithinAt)
      (by
        intro p hp
        simp only [S_k, Finset.mem_insert] at hp
        rcases hp with rfl | rfl | hpZ
        · simpa [r, f] using residue_at_one hδ t
        · simpa [r, f] using residue_at_zero hδ t
        · have hp1 : p ≠ 1 := fun h => h1_not_Zk (h ▸ hpZ)
          have hp0 : p ≠ 0 := fun h => h0_not_Zk (h ▸ hpZ)
          simpa [r, f, hp1, hp0] using residue_at_zero_rho hδ t ((hmem_Zk p).mp hpZ).1)
    rw [hRes]
    -- Expand `∑ p ∈ insert 1 (insert 0 Z_k), r p`
    have h1_not_ins : (1 : ℂ) ∉ insert (0 : ℂ) Z_k := by
      simp [h1_not_Zk]
    rw [Finset.sum_insert h1_not_ins, Finset.sum_insert h0_not_Zk]
    simp only [r, ↓reduceIte, show (0 : ℂ) ≠ 1 by norm_num]
    -- Regroup `∑ p ∈ Z_k` into `∑ i ∈ I_k` via fiber cardinality `ncard_setOf_riemannXiZeros_eq`!
    have hZ_sum : ∑ p ∈ Z_k,
          (if p = 1 then Complex.exp (t : ℂ) * hannHat δ 1
           else if p = 0 then -logDeriv riemannZeta 0
           else -(((MeromorphicOn.divisor riemannXi ⊤ p).toNat : ℂ)) * hannZeroTerm δ t p) =
        -(∑ i ∈ I_k, hannZeroTerm δ t (riemannXiZeros i)) := by
      have hfib : ∑ i ∈ I_k, hannZeroTerm δ t (riemannXiZeros i) =
          ∑ p ∈ Z_k, ∑ _i ∈ I_k.filter (fun i => riemannXiZeros i = p), hannZeroTerm δ t p := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := riemannXiZeros) (t := Z_k)
          (fun i hi => Finset.mem_image_of_mem _ hi)]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i hi => ?_
        rw [(Finset.mem_filter.mp hi).2]
      rw [hfib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp1 : p ≠ 1 := fun h => h1_not_Zk (h ▸ hp)
      have hp0 : p ≠ 0 := fun h => h0_not_Zk (h ▸ hp)
      simp only [hp1, hp0, ↓reduceIte, Finset.sum_const, nsmul_eq_mul, neg_mul]
      congr 2
      have hcard_eq : (I_k.filter (fun i => riemannXiZeros i = p)).card =
          (MeromorphicOn.divisor riemannXi ⊤ p).toNat := by
        rw [← ncard_setOf_riemannXiZeros_eq p]
        have hfin_p := finite_setOf_riemannXiZeros_eq p
        rw [Set.ncard_eq_toFinset_card _ hfin_p]
        congr 1; ext i
        simp only [Finset.mem_filter, hmem_Ik, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
        constructor
        · exact fun h => h.2
        · intro heq
          refine ⟨?_, heq⟩
          rw [heq]; exact ((hmem_Zk p).mp hp).2
      exact_mod_cast hcard_eq.symm
    rw [hZ_sum]; ring
  -- Now take `k → ∞`!
  -- 1. Right vertical edge `verticalEdge f 2 (-H k) (H k) → (psiSmooth δ t : ℂ)`
  have hRight_int : Integrable (fun y : ℝ => f (Rectangle.xy 2 y)) := by
    have hL_bound : ∀ y : ℝ, ‖-logDeriv riemannZeta (2 + (y : ℂ) * I)‖ ≤
        ∑' n : ℕ, ‖LSeries.term (fun k => (Λ k : ℂ)) 2 n‖ := by
      intro y
      have h1 := LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := 2 + (y : ℂ) * I) (by simp)
      have hSum := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := 2 + (y : ℂ) * I) (by simp)
      have heq : -logDeriv riemannZeta (2 + (y : ℂ) * I) =
          LSeries (fun k => (Λ k : ℂ)) (2 + (y : ℂ) * I) := by
        rw [h1, logDeriv_apply, neg_div]
      rw [heq, LSeries]
      refine (norm_tsum_le_tsum_norm hSum.norm).trans (le_of_eq ?_)
      congr 1; ext n
      by_cases h0 : n = 0
      · subst h0; simp [LSeries.term]
      · simp only [LSeries.term, h0, ↓reduceIte, norm_div]
        congr 1
        rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h0),
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h0)]
        simp
    have hcont_L : Continuous (fun y : ℝ => -logDeriv riemannZeta (2 + (y : ℂ) * I)) := by
      refine continuous_iff_continuousAt.mpr fun y => ?_
      have h1 : (2 : ℂ) + (y : ℂ) * I ≠ 1 := fun h => by
        have := congrArg Complex.re h; simp at this
      have hne0 : riemannZeta (2 + (y : ℂ) * I) ≠ 0 :=
        riemannZeta_ne_zero_of_one_lt_re (by simp)
      have hAn : AnalyticAt ℂ riemannZeta (2 + (y : ℂ) * I) := by
        have hOpen : DifferentiableOn ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
          fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
        exact hOpen.analyticAt (isOpen_compl_singleton.mem_nhds h1)
      exact ContinuousAt.comp (f := fun w : ℝ => (2 : ℂ) + (w : ℂ) * I)
        (g := fun z => -logDeriv riemannZeta z) (hAn.deriv.div hAn hne0).continuousAt.neg (by fun_prop)
    have hne2 : ∀ y : ℝ, (2 : ℂ) + (y : ℂ) * I ≠ 0 := fun y h => by
      have := congrArg Complex.re h; simp at this
    set M2 : ℝ := ∑' n : ℕ, ‖LSeries.term (fun k => (Λ k : ℂ)) 2 n‖
    refine (((integrable_norm_hannHat_div hδ (by norm_num : (0 : ℝ) < 2)).const_mul (Real.exp (2 * t))).const_mul M2).mono' ?_ ?_
    · have hc2 : Continuous (fun y : ℝ => Complex.exp ((2 + (y : ℂ) * I) * (t : ℂ))) := by fun_prop
      have hc3 : Continuous (fun y : ℝ => hannHat δ (2 + (y : ℂ) * I)) :=
        (differentiable_hannHat hδ).continuous.comp (by fun_prop)
      exact (((hcont_L.mul hc2).mul hc3).div (by fun_prop) hne2).aestronglyMeasurable
    · refine Eventually.of_forall fun y => ?_
      dsimp only [f, Rectangle.xy]
      simp only [Complex.ofReal_ofNat]
      rw [mul_div_assoc, norm_mul, norm_mul, Complex.norm_exp]
      have hre : ((2 + (y : ℂ) * I) * (t : ℂ)).re = 2 * t := by simp
      rw [hre]
      have h1 := hL_bound y
      have h2 := mul_le_mul_of_nonneg_right h1
        (mul_nonneg (Real.exp_nonneg (2 * t)) (norm_nonneg (hannHat δ (2 + (y : ℂ) * I) / (2 + (y : ℂ) * I))))
      have h3 : ‖-logDeriv riemannZeta (2 + (y : ℂ) * I)‖ * Real.exp (2 * t) *
            ‖hannHat δ (2 + (y : ℂ) * I) / (2 + (y : ℂ) * I)‖ =
          ‖-logDeriv riemannZeta (2 + (y : ℂ) * I)‖ *
            (Real.exp (2 * t) * ‖hannHat δ (2 + (y : ℂ) * I) / (2 + (y : ℂ) * I)‖) := by ring
      linarith
  have hH_top : Tendsto H atTop atTop :=
    tendsto_atTop_mono' atTop (by filter_upwards [eventually_ge_atTop 20] with k hk using (hH_Icc k hk).1)
      tendsto_natCast_atTop_atTop
  have hH_bot : Tendsto (fun k => -(H k)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hH_top
  have hLimRight : Tendsto (fun k => Rectangle.verticalEdge f 2 (-(H k)) (H k)) atTop
      (𝓝 (psiSmooth δ t : ℂ)) := by
    rw [psiSmooth_eq_vertical_integral hδ t]
    have ht := (intervalIntegral_tendsto_integral hRight_int hH_bot hH_top).div_const (2 * (Real.pi : ℂ))
    simpa only [Rectangle.verticalEdge, Rectangle.xy, Complex.ofReal_ofNat] using ht
  -- 2. Left vertical edge `verticalEdge f (-3/2) (-H k) (H k) → L_val`
  have ⟨hLeft_int, hLeft_norm⟩ := integrable_and_norm_left_edge_le hδ hδ_le t
  set L_val : ℂ := (∫ y : ℝ, f (Rectangle.xy (-(3 / 2 : ℝ)) y)) / (2 * (Real.pi : ℂ))
  have hLeft_int' : Integrable (fun y : ℝ => f (Rectangle.xy (-(3 / 2 : ℝ)) y)) := by
    simpa only [f, Rectangle.xy, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat] using hLeft_int
  have hLimLeft : Tendsto (fun k => Rectangle.verticalEdge f (-(3 / 2 : ℝ)) (-(H k)) (H k)) atTop
      (𝓝 L_val) := by
    exact (intervalIntegral_tendsto_integral hLeft_int' hH_bot hH_top).div_const (2 * (Real.pi : ℂ))
  -- 3. Finite zero sum `∑ i ∈ I_k → ∑' i`
  have hLimZeros : Tendsto (fun k : ℕ =>
      ∑ i ∈ (finite_setOf_norm_riemannXiZeros_le (H k + 1)).toFinset.filter
        (fun i => |(riemannXiZeros i).im| < H k),
        hannZeroTerm δ t (riemannXiZeros i)) atTop
      (𝓝 (∑' i : RiemannXiZerosIndex, hannZeroTerm δ t (riemannXiZeros i))) := by
    have hhas := (summable_hannZeroTerm hδ t).hasSum
    rw [HasSum] at hhas
    refine hhas.comp (Filter.tendsto_atTop_atTop.mpr fun F => ?_)
    -- Choose `K_F` so `H k > ∑ i ∈ F, |(ρᵢ).im| ≥ |(ρᵢ).im|` for all `i ∈ F` and `k ≥ K_F`
    set M_F : ℝ := ∑ i ∈ F, |(riemannXiZeros i).im|
    refine ⟨max 20 (Nat.ceil M_F + 1), fun k hk => ?_⟩
    have hk20 : 20 ≤ k := le_trans (le_max_left _ _) hk
    have hkM : M_F < H k := by
      have h1 : Nat.ceil M_F + 1 ≤ k := le_trans (le_max_right _ _) hk
      have h2 : M_F ≤ (Nat.ceil M_F : ℝ) := Nat.le_ceil M_F
      have h3 : (Nat.ceil M_F : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h1
      linarith [(hH_Icc k hk20).1]
    intro i hiF
    have him : |(riemannXiZeros i).im| < H k :=
      lt_of_le_of_lt (Finset.single_le_sum (f := fun j => |(riemannXiZeros j).im|) (fun j _ => abs_nonneg _) hiF) hkM
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    refine ⟨?_, him⟩
    calc ‖riemannXiZeros i‖ ≤ |(riemannXiZeros i).re| + |(riemannXiZeros i).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = 1 / 2 + |(riemannXiZeros i).im| := by
          rw [riemannXiZeros_re_eq_half i, abs_of_pos (by norm_num)]
      _ ≤ H k + 1 := by linarith
  -- 4. Combine limits of LHS and RHS of `hRect`!
  have hLimLHS : Tendsto (fun k => Rectangle.boundaryIntegral f (-(3 / 2 : ℝ)) 2 (-(H k)) (H k))
      atTop (𝓝 ((psiSmooth δ t : ℂ) - L_val)) := by
    have h := (hLimRight.sub hLimLeft).add (hBot.sub hTop)
    simpa only [Rectangle.boundaryIntegral, sub_zero, add_zero] using h
  have hLimRHS : Tendsto (fun k => Rectangle.boundaryIntegral f (-(3 / 2 : ℝ)) 2 (-(H k)) (H k))
      atTop (𝓝 (Complex.exp (t : ℂ) * hannHat δ 1 - logDeriv riemannZeta 0 -
        ∑' i : RiemannXiZerosIndex, hannZeroTerm δ t (riemannXiZeros i))) := by
    have ht := ((tendsto_const_nhds (x := Complex.exp (t : ℂ) * hannHat δ 1 - logDeriv riemannZeta 0)).sub hLimZeros)
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 20] with k hk
    exact (hRect k hk).symm
  have hEq_lim : (psiSmooth δ t : ℂ) - L_val =
      Complex.exp (t : ℂ) * hannHat δ 1 - logDeriv riemannZeta 0 -
        ∑' i : RiemannXiZerosIndex, hannZeroTerm δ t (riemannXiZeros i) :=
    tendsto_nhds_unique hLimLHS hLimRHS
  have hRea : (psiSmooth δ t : ℂ) - Complex.exp (t : ℂ) * hannHat δ 1 +
      ∑' i : RiemannXiZerosIndex, hannZeroTerm δ t (riemannXiZeros i) =
      -logDeriv riemannZeta 0 + L_val := by
    linear_combination hEq_lim
  rw [hRea]
  have hLnorm' : ‖L_val‖ ≤ Real.exp (-(3 / 2 : ℝ) * t) * leftEdgeConst δ := by
    simpa only [L_val, f, Rectangle.xy, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat] using hLeft_norm
  calc ‖-logDeriv riemannZeta 0 + L_val‖
      ≤ ‖-logDeriv riemannZeta 0‖ + ‖L_val‖ := norm_add_le _ _
    _ = ‖logDeriv riemannZeta 0‖ + ‖L_val‖ := by rw [norm_neg]
    _ ≤ 2 + Real.exp (-(3 / 2 : ℝ) * t) * leftEdgeConst δ :=
        add_le_add norm_logDeriv_riemannZeta_zero_le hLnorm'

/-! ### 3. Explicit Full-RH Tail Bound Above `H ≥ 530` (`norm_hann_zero_tail_le`) -/

/-- The count of `RiemannXiZerosIndex` in `0 < Im ρ < T` equals `riemannZeta.N T`. -/
private lemma ncard_riemannXiZeros_Ioo_eq_N {T : ℝ} (hT : 0 < T) :
    ({i : RiemannXiZerosIndex | 0 < (riemannXiZeros i).im ∧ (riemannXiZeros i).im < T}.ncard : ℝ) =
      riemannZeta.N T := by
  classical
  set S_I : Set RiemannXiZerosIndex :=
    {i : RiemannXiZerosIndex | 0 < (riemannXiZeros i).im ∧ (riemannXiZeros i).im < T}
  have hS_sub : S_I ⊆ {i : RiemannXiZerosIndex | ‖riemannXiZeros i‖ ≤ T + 1} := by
    intro i hi
    calc ‖riemannXiZeros i‖ ≤ |(riemannXiZeros i).re| + |(riemannXiZeros i).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = 1 / 2 + (riemannXiZeros i).im := by
          rw [riemannXiZeros_re_eq_half i, abs_of_pos (by norm_num), abs_of_pos hi.1]
      _ ≤ T + 1 := by linarith [hi.2]
  have hS_fin : S_I.Finite := (finite_setOf_norm_riemannXiZeros_le (T + 1)).subset hS_sub
  set I_T : Finset RiemannXiZerosIndex := hS_fin.toFinset
  set Z_T : Finset ℂ := I_T.image riemannXiZeros
  have hmem_I : ∀ i, i ∈ I_T ↔ 0 < (riemannXiZeros i).im ∧ (riemannXiZeros i).im < T := fun i => by
    simp [I_T, S_I]
  have hmem_Z : ∀ z : ℂ, z ∈ Z_T ↔
      riemannXi z = 0 ∧ z.re ∈ Set.Ioo (0 : ℝ) 1 ∧ z.im ∈ Set.Ioo (0 : ℝ) T := by
    intro z
    simp only [Z_T, Finset.mem_image, hmem_I, Set.mem_Ioo]
    constructor
    · rintro ⟨i, ⟨h0, h1⟩, rfl⟩
      exact ⟨riemannXiZeros_eq_zero i,
        ⟨riemannXiZeros_re_pos i, riemannXiZeros_re_lt_one i⟩, ⟨h0, h1⟩⟩
    · rintro ⟨hξ, _, ⟨h0, h1⟩⟩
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
        by_contra h0'; push Not at h0'
        have hz0 : analyticOrderNatAt riemannXi z = 0 := Nat.eq_zero_of_le_zero h0'
        rw [hz0, Nat.cast_zero] at hcast; exact hne0 hcast.symm
      have hsupp : z ∈ (MeromorphicOn.divisor riemannXi ⊤).support := by
        rw [Function.mem_support]; intro h0'; rw [h0'] at hord_pos; simp at hord_pos
      exact ⟨⟨⟨z, hsupp⟩, ⟨0, hord_pos⟩⟩, ⟨h0, h1⟩, rfl⟩
  rw [Set.ncard_eq_toFinset_card S_I hS_fin]
  change (I_T.card : ℝ) = riemannZeta.N T
  rw [riemannZeta.N_eq_tsum_riemannXi_order T]
  have hB_eq : {z : ℂ | riemannXi z = 0 ∧ z.re ∈ Set.Ioo (0 : ℝ) 1 ∧ z.im ∈ Set.Ioo (0 : ℝ) T} =
      (Z_T : Set ℂ) := by
    ext z; exact (hmem_Z z).symm
  have hts : (∑' ρ : {z : ℂ // riemannXi z = 0 ∧ z.re ∈ Set.Ioo (0 : ℝ) 1 ∧ z.im ∈ Set.Ioo (0 : ℝ) T},
        (((meromorphicOrderAt riemannXi (ρ : ℂ)).untopD 0 : ℤ) : ℝ)) =
      ∑' ρ : (Z_T : Set ℂ), (((meromorphicOrderAt riemannXi (ρ : ℂ)).untopD 0 : ℤ) : ℝ) :=
    (Set.equivOfEq hB_eq).tsum_eq
      (fun ρ => (((meromorphicOrderAt riemannXi (ρ : ℂ)).untopD 0 : ℤ) : ℝ))
  rw [hts]
  -- Convert `∑' ρ : (Z_T : Set ℂ)` into `∑ z ∈ Z_T`
  rw [tsum_fintype]
  have hsum_coe : (∑ ρ : (Z_T : Set ℂ),
      (((meromorphicOrderAt riemannXi (ρ : ℂ)).untopD 0 : ℤ) : ℝ)) =
      ∑ z ∈ Z_T, (((meromorphicOrderAt riemannXi z).untopD 0 : ℤ) : ℝ) := by
    exact Finset.sum_coe_sort Z_T (fun z => (((meromorphicOrderAt riemannXi z).untopD 0 : ℤ) : ℝ))
  rw [hsum_coe]
  -- Count `I_T.card` fiberwise over `Z_T`
  have hcard : (I_T.card : ℝ) = ∑ z ∈ Z_T, ((I_T.filter (fun i => riemannXiZeros i = z)).card : ℝ) := by
    have h1 : I_T.card = ∑ z ∈ Z_T, (I_T.filter (fun i => riemannXiZeros i = z)).card := by
      rw [Finset.card_eq_sum_ones,
        ← Finset.sum_fiberwise_of_maps_to (g := riemannXiZeros) (t := Z_T)
          (fun i hi => Finset.mem_image_of_mem _ hi)]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.card_eq_sum_ones]
    exact_mod_cast h1
  rw [hcard]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hcard_z : (I_T.filter (fun i => riemannXiZeros i = z)).card =
      (MeromorphicOn.divisor riemannXi ⊤ z).toNat := by
    rw [← ncard_setOf_riemannXiZeros_eq z]
    have hfin_z := finite_setOf_riemannXiZeros_eq z
    rw [Set.ncard_eq_toFinset_card _ hfin_z]
    congr 1; ext i
    simp only [Finset.mem_filter, hmem_I, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    constructor
    · exact fun h => h.2
    · intro heq
      refine ⟨?_, heq⟩
      rw [heq]; exact ((hmem_Z z).mp hz).2.2
  rw [hcard_z]
  have hdiv : MeromorphicOn.divisor riemannXi ⊤ z = (meromorphicOrderAt riemannXi z).untopD 0 := by
    rw [Set.top_eq_univ]
    exact MeromorphicOn.divisor_apply analyticOnNhd_riemannXi.meromorphicOn (Set.mem_univ z)
  have hnn : 0 ≤ MeromorphicOn.divisor riemannXi ⊤ z := by
    rw [divisor_eq_analyticOrderNatAt analyticOnNhd_riemannXi]; positivity
  rw [← hdiv]
  exact_mod_cast Int.toNat_of_nonneg hnn

private lemma sum_inv_pow3_le {H : ℝ} (hH : 1 < H) (M : ℕ) :
    ∑ m ∈ Finset.range M, (1 : ℝ) / (H + (m : ℝ)) ^ 3 ≤ 1 / (2 * (H - 1) ^ 2) := by
  have hterm : ∀ m : ℕ, (1 : ℝ) / (H + (m : ℝ)) ^ 3 ≤
      (1 / 2 : ℝ) * (1 / (H - 1 + (m : ℝ)) ^ 2 - 1 / (H - 1 + ((m + 1 : ℕ) : ℝ)) ^ 2) := by
    intro m
    set b : ℝ := H - 1 + (m : ℝ)
    have hb : 0 < b := by dsimp only [b]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hbp1 : H + (m : ℝ) = b + 1 := by dsimp only [b]; ring
    have hbp2 : H - 1 + ((m + 1 : ℕ) : ℝ) = b + 1 := by dsimp only [b]; push_cast; ring
    rw [hbp1, hbp2]
    have hb1 : 0 < b + 1 := by linarith
    rw [div_sub_div _ _ (pow_ne_zero 2 hb.ne') (pow_ne_zero 2 hb1.ne'), one_mul, mul_one,
      mul_div_assoc', div_le_div_iff₀ (pow_pos hb1 3) (by positivity)]
    nlinarith [sq_pos_of_pos hb, sq_pos_of_pos hb1]
  calc ∑ m ∈ Finset.range M, (1 : ℝ) / (H + (m : ℝ)) ^ 3
      ≤ ∑ m ∈ Finset.range M,
          (1 / 2 : ℝ) * (1 / (H - 1 + (m : ℝ)) ^ 2 - 1 / (H - 1 + ((m + 1 : ℕ) : ℝ)) ^ 2) :=
        Finset.sum_le_sum fun m _ => hterm m
    _ = (1 / 2 : ℝ) * ∑ m ∈ Finset.range M,
          (1 / (H - 1 + (m : ℝ)) ^ 2 - 1 / (H - 1 + ((m + 1 : ℕ) : ℝ)) ^ 2) := by
        rw [← Finset.mul_sum]
    _ = (1 / 2 : ℝ) * (1 / (H - 1 + (0 : ℕ)) ^ 2 - 1 / (H - 1 + (M : ℝ)) ^ 2) := by
        rw [Finset.sum_range_sub' (fun k : ℕ => (1 : ℝ) / (H - 1 + (k : ℝ)) ^ 2) M]
    _ ≤ (1 / 2 : ℝ) * (1 / (H - 1) ^ 2) := by
        have hpos : 0 ≤ (1 : ℝ) / (H - 1 + (M : ℝ)) ^ 2 := by positivity
        simp only [Nat.cast_zero, add_zero]
        linarith
    _ = 1 / (2 * (H - 1) ^ 2) := by rw [one_div_mul_one_div]

private lemma sum_inv_pow4_le {H : ℝ} (hH : 1 < H) (M : ℕ) :
    ∑ m ∈ Finset.range M, (1 : ℝ) / (H + (m : ℝ)) ^ 4 ≤ 1 / (3 * (H - 1) ^ 3) := by
  have hterm : ∀ m : ℕ, (1 : ℝ) / (H + (m : ℝ)) ^ 4 ≤
      (1 / 3 : ℝ) * (1 / (H - 1 + (m : ℝ)) ^ 3 - 1 / (H - 1 + ((m + 1 : ℕ) : ℝ)) ^ 3) := by
    intro m
    set b : ℝ := H - 1 + (m : ℝ)
    have hb : 0 < b := by dsimp only [b]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hbp1 : H + (m : ℝ) = b + 1 := by dsimp only [b]; ring
    have hbp2 : H - 1 + ((m + 1 : ℕ) : ℝ) = b + 1 := by dsimp only [b]; push_cast; ring
    rw [hbp1, hbp2]
    have hb1 : 0 < b + 1 := by linarith
    rw [div_sub_div _ _ (pow_ne_zero 3 hb.ne') (pow_ne_zero 3 hb1.ne'), one_mul, mul_one,
      mul_div_assoc', div_le_div_iff₀ (pow_pos hb1 4) (by positivity)]
    have hpoly : 3 * b ^ 3 * (b + 1) ^ 3 ≤ ((b + 1) ^ 3 - b ^ 3) * (b + 1) ^ 4 := by
      have hdiff : ((b + 1) ^ 3 - b ^ 3) * (b + 1) - 3 * b ^ 3 = 6 * b ^ 2 + 4 * b + 1 := by ring
      have hpos : 0 ≤ (6 * b ^ 2 + 4 * b + 1) * (b + 1) ^ 3 := by positivity
      nlinarith only [hdiff, hpos]
    nlinarith only [hpoly]
  calc ∑ m ∈ Finset.range M, (1 : ℝ) / (H + (m : ℝ)) ^ 4
      ≤ ∑ m ∈ Finset.range M,
          (1 / 3 : ℝ) * (1 / (H - 1 + (m : ℝ)) ^ 3 - 1 / (H - 1 + ((m + 1 : ℕ) : ℝ)) ^ 3) :=
        Finset.sum_le_sum fun m _ => hterm m
    _ = (1 / 3 : ℝ) * (1 / (H - 1) ^ 3 - 1 / (H - 1 + (M : ℝ)) ^ 3) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k : ℕ => (1 : ℝ) / (H - 1 + (k : ℝ)) ^ 3) M]
        simp
    _ ≤ (1 / 3 : ℝ) * (1 / (H - 1) ^ 3) := by
        have hpos : 0 ≤ (1 : ℝ) / (H - 1 + (M : ℝ)) ^ 3 := by
          have : 0 < H - 1 + (M : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M]
          positivity
        linarith
    _ = 1 / (3 * (H - 1) ^ 3) := by rw [one_div_mul_one_div]

private lemma sum_inv_pow5_le {H : ℝ} (hH : 1 < H) (M : ℕ) :
    ∑ m ∈ Finset.range M, (1 : ℝ) / (H + (m : ℝ)) ^ 5 ≤ 1 / (4 * (H - 1) ^ 4) := by
  have hterm : ∀ m : ℕ, (1 : ℝ) / (H + (m : ℝ)) ^ 5 ≤
      (1 / 4 : ℝ) * (1 / (H - 1 + (m : ℝ)) ^ 4 - 1 / (H - 1 + ((m + 1 : ℕ) : ℝ)) ^ 4) := by
    intro m
    set b : ℝ := H - 1 + (m : ℝ)
    have hb : 0 < b := by dsimp only [b]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hbp1 : H + (m : ℝ) = b + 1 := by dsimp only [b]; ring
    have hbp2 : H - 1 + ((m + 1 : ℕ) : ℝ) = b + 1 := by dsimp only [b]; push_cast; ring
    rw [hbp1, hbp2]
    have hb1 : 0 < b + 1 := by linarith
    rw [div_sub_div _ _ (pow_ne_zero 4 hb.ne') (pow_ne_zero 4 hb1.ne'), one_mul, mul_one,
      mul_div_assoc', div_le_div_iff₀ (pow_pos hb1 5) (by positivity)]
    have hpoly : 4 * b ^ 4 * (b + 1) ^ 4 ≤ ((b + 1) ^ 4 - b ^ 4) * (b + 1) ^ 5 := by
      have hdiff : ((b + 1) ^ 4 - b ^ 4) * (b + 1) - 4 * b ^ 4 =
          10 * b ^ 3 + 10 * b ^ 2 + 5 * b + 1 := by ring
      have hpos : 0 ≤ (10 * b ^ 3 + 10 * b ^ 2 + 5 * b + 1) * (b + 1) ^ 4 := by positivity
      nlinarith only [hdiff, hpos]
    nlinarith only [hpoly]
  calc ∑ m ∈ Finset.range M, (1 : ℝ) / (H + (m : ℝ)) ^ 5
      ≤ ∑ m ∈ Finset.range M,
          (1 / 4 : ℝ) * (1 / (H - 1 + (m : ℝ)) ^ 4 - 1 / (H - 1 + ((m + 1 : ℕ) : ℝ)) ^ 4) :=
        Finset.sum_le_sum fun m _ => hterm m
    _ = (1 / 4 : ℝ) * (1 / (H - 1) ^ 4 - 1 / (H - 1 + (M : ℝ)) ^ 4) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k : ℕ => (1 : ℝ) / (H - 1 + (k : ℝ)) ^ 4) M]
        simp
    _ ≤ (1 / 4 : ℝ) * (1 / (H - 1) ^ 4) := by
        have hpos : 0 ≤ (1 : ℝ) / (H - 1 + (M : ℝ)) ^ 4 := by positivity
        linarith
    _ = 1 / (4 * (H - 1) ^ 4) := by rw [one_div_mul_one_div]

private lemma abel_sum_range (C w : ℕ → ℝ) (hC0 : C 0 = 0) (M : ℕ) :
    ∑ m ∈ Finset.range M, (C (m + 1) - C m) * w m =
      C M * w M + ∑ m ∈ Finset.range M, C (m + 1) * (w m - w (m + 1)) := by
  induction M with
  | zero => simp [hC0]
  | succ M ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

/-- Explicit upper bound on `∑'_{Im ρ > H} 1 / (Im ρ)^4` for `H ≥ 530`. -/
def invFourthTailBound (H : ℝ) : ℝ :=
  let L := Real.log ((H + 3) / (2 * Real.pi))
  (4 / 3 : ℝ) * (L / (2 * Real.pi)) * (1 + 3 / H) / (H - 1) ^ 3 +
    2 * (1 / (2 * Real.pi * (H + 3))) * (1 + 3 / H) / (H - 1) ^ 2 +
    7 / (H - 1) ^ 4

/-- Explicit Full-RH tail constant `hannTailConst δ H` (`≈ 0.0378` at `δ = 0.008, H = 1184`). -/
def hannTailConst (δ H : ℝ) : ℝ :=
  2 * (Real.pi ^ 2 * Real.exp (δ / 2) /
    ((1 - (Real.pi ^ 2 + δ ^ 2 / 4) / (δ * H) ^ 2) * δ ^ 3)) *
    invFourthTailBound H

/-- Tighter upper bound on `∑'_{Im ρ > H} 1 / (Im ρ)^4` when `q` positive zeros (counted with
    multiplicity) are certified in `(0, H]`, subtracting the exact telescoping boundary term
    `q / H ^ 4` from discrete Abel summation (`3.04×` tighter at `H = 3.15 × 10^{10}`). -/
def invFourthTailBoundSub (H q : ℝ) : ℝ :=
  invFourthTailBound H - q / H ^ 4

/-- Tighter Full-RH tail constant `hannTailConstSub δ H q` using `invFourthTailBoundSub H q`. -/
def hannTailConstSub (δ H q : ℝ) : ℝ :=
  2 * (Real.pi ^ 2 * Real.exp (δ / 2) /
    ((1 - (Real.pi ^ 2 + δ ^ 2 / 4) / (δ * H) ^ 2) * δ ^ 3)) *
    invFourthTailBoundSub H q

private lemma sum_pos_inv_fourth_le_sub {H : ℝ} (hH : 530 ≤ H)
    (Q : Finset RiemannXiZerosIndex)
    (hQ : ∀ i ∈ Q, 0 < (riemannXiZeros i).im ∧ (riemannXiZeros i).im ≤ H)
    (F : Finset RiemannXiZerosIndex) (hF : ∀ i ∈ F, H < (riemannXiZeros i).im) :
    ∑ i ∈ F, (1 : ℝ) / (riemannXiZeros i).im ^ 4 ≤ invFourthTailBoundSub H (Q.card : ℝ) := by
  classical
  have hH_gt1 : 1 < H := by linarith
  have hH_pos : 0 < H := by linarith
  set L : ℝ := Real.log ((H + 3) / (2 * Real.pi))
  have hL_nonneg : 0 ≤ L := by
    apply Real.log_nonneg
    rw [one_le_div (by positivity)]
    nlinarith [Real.pi_lt_four]
  set M_F : ℕ := Nat.ceil (∑ i ∈ F, (riemannXiZeros i).im) + 2
  -- Prove `∑ i ∈ F, 1/(Im ρᵢ)^4 ≤ (F.card + Q.card)/(H + M)^4 + invFourthTailBoundSub H Q.card`
  have hStep : ∀ M : ℕ, M_F ≤ M →
      ∑ i ∈ F, (1 : ℝ) / (riemannXiZeros i).im ^ 4 ≤
        ((F.card : ℝ) + (Q.card : ℝ)) / (H + (M : ℝ)) ^ 4 + invFourthTailBoundSub H (Q.card : ℝ) := by
    intro M hM
    let S : ℕ → Finset RiemannXiZerosIndex := fun m =>
      F.filter (fun i => H + (m : ℝ) < (riemannXiZeros i).im ∧ (riemannXiZeros i).im ≤ H + (m : ℝ) + 1)
    let C : ℕ → ℝ := fun n => ((F.filter (fun i => (riemannXiZeros i).im ≤ H + (n : ℝ))).card : ℝ)
    let w : ℕ → ℝ := fun m => (1 : ℝ) / (H + (m : ℝ)) ^ 4
    have hDisj : Set.PairwiseDisjoint (↑(Finset.range M) : Set ℕ) S := by
      intro m₁ _ m₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith
      · have hle : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        linarith
    have hUnion : F = (Finset.range M).biUnion S := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_range, S, Finset.mem_filter]
      constructor
      · intro hiF
        have hiH : H < (riemannXiZeros i).im := hF i hiF
        set d : ℝ := (riemannXiZeros i).im - H
        have hd_pos : 0 < d := by linarith
        set m : ℕ := Nat.ceil d - 1
        have hceil_pos : 1 ≤ Nat.ceil d := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hd_pos)
        have hm_eq : (m : ℝ) + 1 = (Nat.ceil d : ℝ) := by
          dsimp only [m]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]; ring
        have hm_lt_d : (m : ℝ) < d := by
          by_contra hge; push Not at hge
          have hle : Nat.ceil d ≤ m := Nat.ceil_le.mpr hge
          omega
        have hd_le : d ≤ (m : ℝ) + 1 := by rw [hm_eq]; exact Nat.le_ceil d
        have hm_lt_M : m < M := by
          have him_le_sum : (riemannXiZeros i).im ≤ ∑ j ∈ F, (riemannXiZeros j).im :=
            Finset.single_le_sum (fun j hj => (lt_trans hH_pos (hF j hj)).le) hiF
          have h1 : d ≤ ∑ j ∈ F, (riemannXiZeros j).im := by dsimp only [d]; linarith
          have h2 : Nat.ceil d ≤ Nat.ceil (∑ j ∈ F, (riemannXiZeros j).im) :=
            Nat.ceil_mono h1
          omega
        exact ⟨m, hm_lt_M, hiF, by dsimp only [d] at hm_lt_d; linarith, by dsimp only [d] at hd_le; linarith⟩
      · rintro ⟨_, _, hiF, _, _⟩; exact hiF
    -- Bound the sum by unit shells
    have hShell_le : ∑ i ∈ F, (1 : ℝ) / (riemannXiZeros i).im ^ 4 ≤
        ∑ m ∈ Finset.range M, ((S m).card : ℝ) * w m := by
      conv_lhs => rw [hUnion]
      rw [Finset.sum_biUnion hDisj]
      refine Finset.sum_le_sum fun m _ => ?_
      calc ∑ i ∈ S m, (1 : ℝ) / (riemannXiZeros i).im ^ 4
          ≤ ∑ _i ∈ S m, w m := by
            refine Finset.sum_le_sum fun i hi => ?_
            have h1 := (Finset.mem_filter.mp hi).2.1
            have hHm_pos : 0 < H + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
            exact one_div_le_one_div_of_le (pow_pos hHm_pos 4) (pow_le_pow_left₀ hHm_pos.le h1.le 4)
        _ = ((S m).card : ℝ) * w m := by rw [Finset.sum_const, nsmul_eq_mul]
    -- Express `((S m).card : ℝ) = C (m + 1) - C m`
    have hC0 : C 0 = 0 := by
      dsimp only [C]
      have hemp : F.filter (fun i => (riemannXiZeros i).im ≤ H + (0 : ℕ)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i hi; simp; linarith [hF i hi]
      rw [hemp]; simp
    have hCM : C M = (F.card : ℝ) := by
      dsimp only [C]
      have hfull : F.filter (fun i => (riemannXiZeros i).im ≤ H + (M : ℝ)) = F := by
        rw [Finset.filter_eq_self]
        intro i hi
        have him_le_sum : (riemannXiZeros i).im ≤ ∑ j ∈ F, (riemannXiZeros j).im :=
          Finset.single_le_sum (fun j hj => (lt_trans hH_pos (hF j hj)).le) hi
        have h1 : (Nat.ceil (∑ j ∈ F, (riemannXiZeros j).im) : ℝ) + 2 ≤ (M : ℝ) := by
          exact_mod_cast hM
        linarith [Nat.le_ceil (∑ j ∈ F, (riemannXiZeros j).im)]
      rw [hfull]
    have hScard : ∀ m : ℕ, ((S m).card : ℝ) = C (m + 1) - C m := by
      intro m
      set A := F.filter (fun i => (riemannXiZeros i).im ≤ H + (m : ℝ))
      set B := F.filter (fun i => (riemannXiZeros i).im ≤ H + ((m + 1 : ℕ) : ℝ))
      have hdisj : Disjoint A (S m) := by
        rw [Finset.disjoint_left]
        intro i hiA hiS
        have h1 := (Finset.mem_filter.mp hiA).2
        have h2 := (Finset.mem_filter.mp hiS).2.1
        linarith
      have hun : A ∪ S m = B := by
        ext i
        simp only [A, B, S, Finset.mem_union, Finset.mem_filter, Nat.cast_add, Nat.cast_one]
        constructor
        · rintro (⟨hi, h1⟩ | ⟨hi, _, h2⟩)
          · exact ⟨hi, by linarith⟩
          · exact ⟨hi, by linarith⟩
        · rintro ⟨hi, hle⟩
          by_cases h1 : (riemannXiZeros i).im ≤ H + (m : ℝ)
          · exact Or.inl ⟨hi, h1⟩
          · exact Or.inr ⟨hi, lt_of_not_ge h1, by linarith⟩
      have hcard_eq : A.card + (S m).card = B.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hun]
      have hcast : (A.card : ℝ) + ((S m).card : ℝ) = (B.card : ℝ) := by exact_mod_cast hcard_eq
      dsimp only [C]; linarith
    -- Apply discrete summation by parts and keep the exact telescoping `-Q.card * (w 0 - w M)`!
    have hAbel : ∑ m ∈ Finset.range M, ((S m).card : ℝ) * w m =
        ((F.card : ℝ) + (Q.card : ℝ)) / (H + (M : ℝ)) ^ 4 - (Q.card : ℝ) / H ^ 4 +
          ∑ m ∈ Finset.range M, (C (m + 1) + (Q.card : ℝ)) * (w m - w (m + 1)) := by
      have h1 : ∑ m ∈ Finset.range M, ((S m).card : ℝ) * w m =
          ∑ m ∈ Finset.range M, (C (m + 1) - C m) * w m :=
        Finset.sum_congr rfl fun m _ => by rw [hScard m]
      have hSplit : ∑ m ∈ Finset.range M, C (m + 1) * (w m - w (m + 1)) =
          (∑ m ∈ Finset.range M, (C (m + 1) + (Q.card : ℝ)) * (w m - w (m + 1))) -
            (Q.card : ℝ) * ∑ m ∈ Finset.range M, (w m - w (m + 1)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ => by ring
      have hTele : ∑ m ∈ Finset.range M, (w m - w (m + 1)) = 1 / H ^ 4 - 1 / (H + (M : ℝ)) ^ 4 := by
        rw [Finset.sum_range_sub' w M]
        simp [w]
      rw [h1, abel_sum_range C w hC0 M, hCM, hSplit, hTele]
      dsimp only [w]; ring
    -- Bound each `C (m + 1) + Q.card` by `N(H + m + 2)` and `w m - w (m + 1)` by `4 / (H + m)^5`
    have hTail_sum : ∑ m ∈ Finset.range M, (C (m + 1) + (Q.card : ℝ)) * (w m - w (m + 1)) ≤
        invFourthTailBound H := by
      have hpt : ∀ m : ℕ, (C (m + 1) + (Q.card : ℝ)) * (w m - w (m + 1)) ≤
          4 * (L / (2 * Real.pi)) * (1 + 3 / H) * (1 / (H + (m : ℝ)) ^ 4) +
            4 * (1 / (2 * Real.pi * (H + 3))) * (1 + 3 / H) * (1 / (H + (m : ℝ)) ^ 3) +
            28 * (1 / (H + (m : ℝ)) ^ 5) := by
        intro m
        set a : ℝ := H + (m : ℝ)
        have ha_ge : H ≤ a := by dsimp only [a]; linarith [Nat.cast_nonneg (α := ℝ) m]
        have ha_pos : 0 < a := by linarith
        have ha1_pos : 0 < a + 1 := by linarith
        -- 1. `0 ≤ w m - w (m + 1) ≤ 4 / a^5`
        have hw_nn : 0 ≤ w m - w (m + 1) := by
          dsimp only [w]
          have hle : H + (m : ℝ) ≤ H + ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
          have h4 := one_div_le_one_div_of_le (pow_pos ha_pos 4) (pow_le_pow_left₀ ha_pos.le hle 4)
          linarith
        have hw_le : w m - w (m + 1) ≤ 4 / a ^ 5 := by
          dsimp only [w]
          have ha1 : H + ((m + 1 : ℕ) : ℝ) = a + 1 := by dsimp only [a]; push_cast; ring
          change 1 / a ^ 4 - 1 / (H + ((m + 1 : ℕ) : ℝ)) ^ 4 ≤ 4 / a ^ 5
          rw [ha1, div_sub_div _ _ (pow_ne_zero 4 ha_pos.ne') (pow_ne_zero 4 ha1_pos.ne'),
            one_mul, mul_one, div_le_div_iff₀ (by positivity) (pow_pos ha_pos 5)]
          have hdiff : 4 * (a + 1) ^ 4 - ((a + 1) ^ 4 - a ^ 4) * a =
              10 * a ^ 3 + 20 * a ^ 2 + 15 * a + 4 := by ring
          have hpos : 0 ≤ (10 * a ^ 3 + 20 * a ^ 2 + 15 * a + 4) * a ^ 4 := by positivity
          nlinarith only [hdiff, hpos]
        -- 2. `C (m + 1) + Q.card ≤ riemannZeta.N (a + 2)` (disjoint union inside `(0, a + 2)`)
        have hC_le_N : C (m + 1) + (Q.card : ℝ) ≤ riemannZeta.N (a + 2) := by
          rw [← ncard_riemannXiZeros_Ioo_eq_N (by linarith : 0 < a + 2)]
          dsimp only [C]
          set Bm := F.filter (fun i => (riemannXiZeros i).im ≤ H + ((m + 1 : ℕ) : ℝ))
          have hdisjBQ : Disjoint Bm Q := by
            rw [Finset.disjoint_left]
            intro i hiB hiQ
            have h1 := hF i (Finset.mem_filter.mp hiB).1
            have h2 := (hQ i hiQ).2
            linarith
          set U : Set RiemannXiZerosIndex :=
            {i | 0 < (riemannXiZeros i).im ∧ (riemannXiZeros i).im < a + 2}
          have hU_fin : U.Finite := by
            refine (finite_setOf_norm_riemannXiZeros_le (a + 3)).subset fun i hi => ?_
            calc ‖riemannXiZeros i‖ ≤ |(riemannXiZeros i).re| + |(riemannXiZeros i).im| :=
                  Complex.norm_le_abs_re_add_abs_im _
              _ = 1 / 2 + (riemannXiZeros i).im := by
                  rw [riemannXiZeros_re_eq_half i, abs_of_pos (by norm_num), abs_of_pos hi.1]
              _ ≤ a + 3 := by linarith [hi.2]
          have hsub : (↑(Bm ∪ Q) : Set RiemannXiZerosIndex) ⊆ U := by
            intro i hi
            rw [Finset.mem_coe, Finset.mem_union] at hi
            rcases hi with hiB | hiQ
            · rw [Finset.mem_filter] at hiB
              refine ⟨lt_trans hH_pos (hF i hiB.1), ?_⟩
              have h1 : H + ((m + 1 : ℕ) : ℝ) = a + 1 := by dsimp only [a]; push_cast; ring
              linarith [hiB.2]
            · exact ⟨(hQ i hiQ).1, by linarith [(hQ i hiQ).2, ha_ge]⟩
          have hle_nat := Set.ncard_le_ncard hsub hU_fin
          rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisjBQ] at hle_nat
          exact_mod_cast hle_nat
        -- 3. `N (a + 2) ≤ (L/(2π))*(1 + 3/H)*a + (1/(2π(H+3)))*(1 + 3/H)*a^2 + 7`
        have hN_le : riemannZeta.N (a + 2) ≤
            (L / (2 * Real.pi)) * (1 + 3 / H) * a +
              (1 / (2 * Real.pi * (H + 3))) * (1 + 3 / H) * a ^ 2 + 7 := by
          have hN := riemannZeta_N_le_explicit (T := a + 2) (by linarith)
          have ha3 : (a + 2) + 1 = a + 3 := by ring
          rw [ha3] at hN
          have hlog : Real.log ((a + 3) / (2 * Real.pi)) ≤ L + (m : ℝ) / (H + 3) := by
            have hdiv : (a + 3) / (2 * Real.pi) =
                ((H + 3) / (2 * Real.pi)) * ((a + 3) / (H + 3)) := by
              field_simp [Real.pi_ne_zero, (by linarith : H + 3 ≠ 0)]
            rw [hdiv, Real.log_mul (by positivity) (by positivity)]
            have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < (a + 3) / (H + 3))
            have h2 : (a + 3) / (H + 3) - 1 = (m : ℝ) / (H + 3) := by
              dsimp only [a]; field_simp [(by linarith : H + 3 ≠ 0)]; ring
            linarith
          have ha3_le : a + 3 ≤ (1 + 3 / H) * a := by
            have : 3 ≤ (3 / H) * a := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hH_pos]; nlinarith
            linarith
          have hm_le_a : (m : ℝ) ≤ a := by dsimp only [a]; linarith
          have hprod : ((a + 3) / (2 * Real.pi)) * Real.log ((a + 3) / (2 * Real.pi)) ≤
              (L / (2 * Real.pi)) * (1 + 3 / H) * a +
                (1 / (2 * Real.pi * (H + 3))) * (1 + 3 / H) * a ^ 2 := by
            calc ((a + 3) / (2 * Real.pi)) * Real.log ((a + 3) / (2 * Real.pi))
                ≤ ((a + 3) / (2 * Real.pi)) * (L + (m : ℝ) / (H + 3)) :=
                  mul_le_mul_of_nonneg_left hlog (by positivity)
              _ = (L / (2 * Real.pi)) * (a + 3) + (1 / (2 * Real.pi * (H + 3))) * ((a + 3) * (m : ℝ)) := by
                  field_simp [Real.pi_ne_zero, (by linarith : H + 3 ≠ 0)]
              _ ≤ (L / (2 * Real.pi)) * ((1 + 3 / H) * a) +
                    (1 / (2 * Real.pi * (H + 3))) * (((1 + 3 / H) * a) * a) := by
                  refine add_le_add (mul_le_mul_of_nonneg_left ha3_le (by positivity))
                    (mul_le_mul_of_nonneg_left
                      (mul_le_mul ha3_le hm_le_a (Nat.cast_nonneg _) (by positivity)) (by positivity))
              _ = (L / (2 * Real.pi)) * (1 + 3 / H) * a +
                    (1 / (2 * Real.pi * (H + 3))) * (1 + 3 / H) * a ^ 2 := by ring
          linarith
        -- 4. Multiply `C (m + 1) + Q.card` by `w m - w (m + 1) ≤ 4 / a^5`
        have hC_bound : C (m + 1) + (Q.card : ℝ) ≤
            (L / (2 * Real.pi)) * (1 + 3 / H) * a +
              (1 / (2 * Real.pi * (H + 3))) * (1 + 3 / H) * a ^ 2 + 7 := hC_le_N.trans hN_le
        calc (C (m + 1) + (Q.card : ℝ)) * (w m - w (m + 1))
            ≤ ((L / (2 * Real.pi)) * (1 + 3 / H) * a +
                (1 / (2 * Real.pi * (H + 3))) * (1 + 3 / H) * a ^ 2 + 7) * (4 / a ^ 5) :=
              mul_le_mul hC_bound hw_le hw_nn (by positivity)
          _ = 4 * (L / (2 * Real.pi)) * (1 + 3 / H) * (1 / a ^ 4) +
                4 * (1 / (2 * Real.pi * (H + 3))) * (1 + 3 / H) * (1 / a ^ 3) +
                28 * (1 / a ^ 5) := by
              field_simp [ha_pos.ne', Real.pi_ne_zero, hH_pos.ne', (by linarith : H + 3 ≠ 0)]
              ring
      calc ∑ m ∈ Finset.range M, (C (m + 1) + (Q.card : ℝ)) * (w m - w (m + 1))
          ≤ ∑ m ∈ Finset.range M,
              (4 * (L / (2 * Real.pi)) * (1 + 3 / H) * (1 / (H + (m : ℝ)) ^ 4) +
                4 * (1 / (2 * Real.pi * (H + 3))) * (1 + 3 / H) * (1 / (H + (m : ℝ)) ^ 3) +
                28 * (1 / (H + (m : ℝ)) ^ 5)) :=
            Finset.sum_le_sum fun m _ => hpt m
        _ = 4 * (L / (2 * Real.pi)) * (1 + 3 / H) *
              (∑ m ∈ Finset.range M, (1 : ℝ) / (H + (m : ℝ)) ^ 4) +
            4 * (1 / (2 * Real.pi * (H + 3))) * (1 + 3 / H) *
              (∑ m ∈ Finset.range M, (1 : ℝ) / (H + (m : ℝ)) ^ 3) +
            28 * (∑ m ∈ Finset.range M, (1 : ℝ) / (H + (m : ℝ)) ^ 5) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ 4 * (L / (2 * Real.pi)) * (1 + 3 / H) * (1 / (3 * (H - 1) ^ 3)) +
            4 * (1 / (2 * Real.pi * (H + 3))) * (1 + 3 / H) * (1 / (2 * (H - 1) ^ 2)) +
            28 * (1 / (4 * (H - 1) ^ 4)) := by
            refine add_le_add (add_le_add ?_ ?_) ?_
            · exact mul_le_mul_of_nonneg_left (sum_inv_pow4_le hH_gt1 M) (by positivity)
            · exact mul_le_mul_of_nonneg_left (sum_inv_pow3_le hH_gt1 M) (by positivity)
            · exact mul_le_mul_of_nonneg_left (sum_inv_pow5_le hH_gt1 M) (by positivity)
        _ = invFourthTailBound H := by
            unfold invFourthTailBound; dsimp only [L]
            field_simp [Real.pi_ne_zero, hH_pos.ne', (by linarith : H + 3 ≠ 0), (by linarith : H - 1 ≠ 0)]
            ring
    unfold invFourthTailBoundSub
    linarith [hShell_le, hAbel, hTail_sum]
  -- Take `M → ∞`: `(F.card + Q.card) / (H + M)^4 → 0`!
  have hLim : Tendsto
      (fun M : ℕ => ((F.card : ℝ) + (Q.card : ℝ)) / (H + (M : ℝ)) ^ 4 + invFourthTailBoundSub H (Q.card : ℝ))
      atTop (𝓝 (0 + invFourthTailBoundSub H (Q.card : ℝ))) := by
    refine Tendsto.add ?_ tendsto_const_nhds
    refine squeeze_zero' (Eventually.of_forall fun M => by positivity) ?_
      (by simpa using (tendsto_const_nhds (x := (F.card : ℝ) + (Q.card : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with M hM1
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    have hM_le : (M : ℝ) ≤ (H + (M : ℝ)) ^ 4 := by
      have h1 : (M : ℝ) ≤ H + (M : ℝ) := by linarith
      have h2 : 1 ≤ H + (M : ℝ) := by linarith
      exact h1.trans (le_self_pow₀ h2 (by norm_num))
    exact div_le_div_of_nonneg_left (by positivity) hM_pos hM_le
  rw [zero_add] at hLim
  exact ge_of_tendsto hLim (eventually_atTop.mpr ⟨M_F, hStep⟩)

private lemma sum_pos_inv_fourth_le {H : ℝ} (hH : 530 ≤ H)
    (F : Finset RiemannXiZerosIndex) (hF : ∀ i ∈ F, H < (riemannXiZeros i).im) :
    ∑ i ∈ F, (1 : ℝ) / (riemannXiZeros i).im ^ 4 ≤ invFourthTailBound H := by
  simpa [invFourthTailBoundSub] using sum_pos_inv_fourth_le_sub hH ∅ (by simp) F hF

/-- Finset of all `ξ`-zeros (with multiplicity) having `|Im ρ| ≤ H`. -/
def zerosUpTo (H : ℝ) : Finset RiemannXiZerosIndex :=
  (finite_setOf_norm_riemannXiZeros_le (H + 1)).toFinset.filter
    (fun i => |(riemannXiZeros i).im| ≤ H)

lemma mem_zerosUpTo {H : ℝ} (i : RiemannXiZerosIndex) :
    i ∈ zerosUpTo H ↔ |(riemannXiZeros i).im| ≤ H := by
  simp only [zerosUpTo, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq,
    and_iff_right_iff_imp]
  intro him
  calc ‖riemannXiZeros i‖ ≤ |(riemannXiZeros i).re| + |(riemannXiZeros i).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ = 1 / 2 + |(riemannXiZeros i).im| := by
        rw [riemannXiZeros_re_eq_half i, abs_of_pos (by norm_num)]
    _ ≤ H + 1 := by linarith

/-- Tighter Full-RH tail bound above `H ≥ 530` given a finite set `Q` of positive `ξ`-zeros
    in `(0, H]`, subtracting `Q.card / H ^ 4` via exact Abel telescoping. -/
theorem norm_hann_zero_tail_le_sub {δ t H : ℝ} (hδ : 0 < δ) (hH : 530 ≤ H)
    (hκ : Real.pi ^ 2 + δ ^ 2 / 4 < (δ * H) ^ 2)
    (Q : Finset RiemannXiZerosIndex)
    (hQ : ∀ i ∈ Q, 0 < (riemannXiZeros i).im ∧ (riemannXiZeros i).im ≤ H) :
    ‖∑' i : {i : RiemannXiZerosIndex // i ∉ zerosUpTo H},
        hannZeroTerm δ t (riemannXiZeros i.1)‖ ≤
      Real.exp (t / 2) * hannTailConstSub δ H (Q.card : ℝ) := by
  classical
  have hH_pos : 0 < H := by linarith
  set A : ℝ := Real.pi ^ 2 * Real.exp (δ / 2) /
    ((1 - (Real.pi ^ 2 + δ ^ 2 / 4) / (δ * H) ^ 2) * δ ^ 3)
  have hA_nonneg : 0 ≤ A := by
    have hκ_pos : 0 < 1 - (Real.pi ^ 2 + δ ^ 2 / 4) / (δ * H) ^ 2 := by
      rw [sub_pos, div_lt_one (by positivity)]; exact hκ
    positivity
  have hs_sub : Summable (fun i : {i : RiemannXiZerosIndex // i ∉ zerosUpTo H} =>
      ‖hannZeroTerm δ t (riemannXiZeros i.1)‖) :=
    (summable_norm_hannZeroTerm hδ t).subtype _
  refine (norm_tsum_le_tsum_norm hs_sub).trans ?_
  obtain ⟨e, he⟩ := exists_equiv_riemannXiZeros_conj
  refine le_of_tendsto hs_sub.hasSum (Eventually.of_forall fun G => ?_)
  set F0 : Finset RiemannXiZerosIndex := G.image Subtype.val
  have hG_eq : ∑ x ∈ G, ‖hannZeroTerm δ t (riemannXiZeros x.1)‖ =
      ∑ i ∈ F0, ‖hannZeroTerm δ t (riemannXiZeros i)‖ :=
    (Finset.sum_image (f := fun i => ‖hannZeroTerm δ t (riemannXiZeros i)‖)
      (fun _ _ _ _ h => Subtype.ext h)).symm
  rw [hG_eq]
  set F_pos := F0.filter (fun i => 0 < (riemannXiZeros i).im)
  set F_neg := F0.filter (fun i => (riemannXiZeros i).im < 0)
  have hF0_gt : ∀ i ∈ F0, H < |(riemannXiZeros i).im| := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨⟨j, hj⟩, _, rfl⟩
    exact lt_of_not_ge ((mem_zerosUpTo j).not.mp hj)
  have hdisj : Disjoint F_pos F_neg := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hun : F0 = F_pos ∪ F_neg := by
    ext i
    simp only [F_pos, F_neg, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hi
      rcases lt_or_gt_of_ne (riemannXiZeros_im_ne_zero i) with hlt | hgt
      · exact Or.inr ⟨hi, hlt⟩
      · exact Or.inl ⟨hi, hgt⟩
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
  have hPos_bound : ∀ F : Finset RiemannXiZerosIndex,
      (∀ i ∈ F, H < (riemannXiZeros i).im) →
      ∑ i ∈ F, ‖hannZeroTerm δ t (riemannXiZeros i)‖ ≤
        Real.exp (t / 2) * A * invFourthTailBoundSub H (Q.card : ℝ) := by
    intro F hF
    calc ∑ i ∈ F, ‖hannZeroTerm δ t (riemannXiZeros i)‖
        ≤ ∑ i ∈ F, Real.exp (t / 2) * A * (1 / (riemannXiZeros i).im ^ 4) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hgt : H < (riemannXiZeros i).im := hF i hi
          have habs : |(riemannXiZeros i).im| = (riemannXiZeros i).im :=
            abs_of_pos (lt_trans hH_pos hgt)
          have hb := norm_hannZeroTerm_le_of_gt (t := t) hδ hH_pos hκ (by rw [habs]; exact hgt)
          rwa [habs] at hb
      _ = Real.exp (t / 2) * A * ∑ i ∈ F, (1 : ℝ) / (riemannXiZeros i).im ^ 4 := by
          rw [← Finset.mul_sum]
      _ ≤ Real.exp (t / 2) * A * invFourthTailBoundSub H (Q.card : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_pos_inv_fourth_le_sub hH Q hQ F hF) (by positivity)
  have hF_pos_gt : ∀ i ∈ F_pos, H < (riemannXiZeros i).im := by
    intro i hi
    have ⟨hi0, hpos⟩ := Finset.mem_filter.mp hi
    have := hF0_gt i hi0
    rwa [abs_of_pos hpos] at this
  have hF_neg_eq : ∑ i ∈ F_neg, ‖hannZeroTerm δ t (riemannXiZeros i)‖ =
      ∑ j ∈ F_neg.image e, ‖hannZeroTerm δ t (riemannXiZeros j)‖ := by
    rw [Finset.sum_image (fun _ _ _ _ h => e.injective h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he i, hannZeroTerm_conj, Complex.norm_conj]
  have hF_neg_gt : ∀ j ∈ F_neg.image e, H < (riemannXiZeros j).im := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    have ⟨hi0, hneg⟩ := Finset.mem_filter.mp hi
    have hgt := hF0_gt i hi0
    rw [abs_of_neg hneg] at hgt
    rw [he i, Complex.conj_im]
    exact hgt
  rw [hun, Finset.sum_union hdisj, hF_neg_eq]
  have h1 := hPos_bound F_pos hF_pos_gt
  have h2 := hPos_bound (F_neg.image e) hF_neg_gt
  have hEq : Real.exp (t / 2) * A * invFourthTailBoundSub H (Q.card : ℝ) +
      Real.exp (t / 2) * A * invFourthTailBoundSub H (Q.card : ℝ) =
      Real.exp (t / 2) * hannTailConstSub δ H (Q.card : ℝ) := by
    unfold hannTailConstSub; dsimp only [A]; ring
  linarith

/-- Explicit Full-RH tail bound above `H ≥ 530`:
    `‖∑'_{i ∉ zerosUpTo H} hannZeroTerm δ t (ρᵢ)‖ ≤ exp(t / 2) * hannTailConst δ H`. -/
theorem norm_hann_zero_tail_le {δ t H : ℝ} (hδ : 0 < δ) (hH : 530 ≤ H)
    (hκ : Real.pi ^ 2 + δ ^ 2 / 4 < (δ * H) ^ 2) :
    ‖∑' i : {i : RiemannXiZerosIndex // i ∉ zerosUpTo H},
        hannZeroTerm δ t (riemannXiZeros i.1)‖ ≤
      Real.exp (t / 2) * hannTailConst δ H := by
  simpa [hannTailConst, hannTailConstSub, invFourthTailBoundSub] using
    norm_hann_zero_tail_le_sub (t := t) hδ hH hκ ∅ (by simp)

/-! ### 4. Identification with `Buthe.ValidZeroList 0 H boxes` & Master Stage-3 Theorem -/

/-- Rational midpoint of a `Buthe.ZeroBox`, cast to `ℝ`. -/
def boxMid (b : Buthe.ZeroBox) : ℝ := (((b.lower + b.upper) / 2 : ℚ) : ℝ)

/-- Normalized (`exp(t/2)` factored out) single-zero contribution at ordinate `γ` on `Re = 1/2`. -/
def hannBoxTerm (δ t γ : ℝ) : ℝ :=
  (Complex.exp (((γ * t : ℝ) : ℂ) * I) *
    hannHat δ ((1 / 2 : ℂ) + (γ : ℂ) * I) / ((1 / 2 : ℂ) + (γ : ℂ) * I)).re

/-- Normalized finite zero sum over certified `boxes` evaluated at rational midpoints `boxMid b`. -/
def hannBoxSum (δ t : ℝ) (boxes : List Buthe.ZeroBox) : ℝ :=
  2 * (boxes.map fun b => (b.multiplicity : ℝ) * hannBoxTerm δ t (boxMid b)).sum

/-- Explicit midpoint substitution error bound for boxes of width `≤ 2⁻⁶⁴`. -/
def hannMidErrConst (δ : ℝ) (boxes : List Buthe.ZeroBox) (Tmax : ℝ) : ℝ :=
  2 * (boxes.map fun b => (b.multiplicity : ℝ)).sum *
    Real.exp (δ / 2) * (2 * (Tmax + δ) + 4) * (1 / (2 : ℝ) ^ 65)

/-- Half-width `(b.upper - b.lower) / 2` of a `Buthe.ZeroBox`, cast to `ℝ`. -/
def boxHalfWidth (b : Buthe.ZeroBox) : ℝ := ((b.upper : ℝ) - (b.lower : ℝ)) / 2

/-- Guaranteed positive lower bound `max (1/2) b.lower` on `‖1/2 + iγ‖` for all `γ ≥ b.lower`. -/
def boxLowerNorm (b : Buthe.ZeroBox) : ℝ := max (1 / 2 : ℝ) (b.lower : ℝ)

/-- Weighted midpoint substitution error bound using `‖ρ‖ ≥ boxLowerNorm b` and actual box
    half-widths `boxHalfWidth b`, avoiding both the uniform `1/2` denominator and the `2⁻⁶⁴` cap. -/
def hannMidErrConstWeighted (δ : ℝ) (boxes : List Buthe.ZeroBox) (Tmax : ℝ) : ℝ :=
  2 * Real.exp (δ / 2) *
    (boxes.map fun b =>
      (b.multiplicity : ℝ) * boxHalfWidth b *
        ((Tmax + δ) / boxLowerNorm b + 1 / boxLowerNorm b ^ 2)).sum

/-- Wide-box analogue of `Buthe.ValidZeroList` dropping the `≤ 2⁻⁶⁴` width cap, so high zeros
    isolated to width `2 r_j` can enter the weighted midpoint error bound directly without `2⁻⁶⁴`
    bisection refinement. -/
def ValidWideZeroList (lo hi : ℕ) (boxes : List Buthe.ZeroBox) : Prop :=
  Buthe.CriticalLineOn lo hi ∧
  boxes.Pairwise (fun a b => a.upper < b.lower) ∧
  (∀ b ∈ boxes, b.lower ≤ b.upper ∧
    0 < b.multiplicity ∧
    (∃! z : ℂ, Buthe.IsZeroInBand lo hi z ∧ b.contains z) ∧
    (∀ z : ℂ, Buthe.IsZeroInBand lo hi z → b.contains z →
      analyticOrderAt riemannZeta z = b.multiplicity)) ∧
  (∀ z : ℂ, Buthe.IsZeroInBand lo hi z → ∃ b ∈ boxes, b.contains z)

lemma ValidWideZeroList.of_validZeroList {lo hi : ℕ} {boxes : List Buthe.ZeroBox}
    (h : Buthe.ValidZeroList lo hi boxes) : ValidWideZeroList lo hi boxes :=
  ⟨h.1, h.2.1, fun b hb =>
      let hb' := h.2.2.1 b hb
      ⟨hb'.1, hb'.2.2.1, hb'.2.2.2.1, hb'.2.2.2.2⟩,
    h.2.2.2⟩

lemma hannZeroTerm_re_half (δ t γ : ℝ) :
    (hannZeroTerm δ t ((1 / 2 : ℂ) + (γ : ℂ) * I)).re =
      Real.exp (t / 2) * hannBoxTerm δ t γ := by
  unfold hannZeroTerm hannBoxTerm
  have hexp : Complex.exp (((1 / 2 : ℂ) + (γ : ℂ) * I) * (t : ℂ)) =
      ((Real.exp (t / 2) : ℝ) : ℂ) * Complex.exp (((γ * t : ℝ) : ℂ) * I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hexp, mul_assoc, mul_div_assoc]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma norm_exp_I_mul_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I)‖ ≤ |a - b| := by
  have hfac : Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I) =
      Complex.exp ((b : ℂ) * I) * (Complex.exp (((a - b : ℝ) : ℂ) * I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    have hadd : (b : ℂ) * I + ((a - b : ℝ) : ℂ) * I = (a : ℂ) * I := by push_cast; ring
    rw [hadd]
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  set θ : ℝ := a - b
  have h1 : Complex.exp ((θ : ℂ) * I) - 1 =
      (((Real.cos θ - 1 : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * I) := by
    rw [Complex.exp_mul_I]; push_cast; ring
  rw [h1, Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one, zero_add]
  have htrig : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
      4 * (Real.sin (θ / 2)) ^ 2 := by
    have hc : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
      have := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      simpa [show 2 * (θ / 2) = θ by ring] using Real.sin_two_mul (θ / 2)
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    rw [hc, hs]; nlinarith
  rw [htrig]
  calc Real.sqrt (4 * (Real.sin (θ / 2)) ^ 2)
      = 2 * |Real.sin (θ / 2)| := by
        rw [show 4 * (Real.sin (θ / 2)) ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 by
          rw [mul_pow, sq_abs]; ring, Real.sqrt_sq (by positivity)]
    _ ≤ 2 * |θ / 2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = |θ| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

/-- Weighted Lipschitz continuity of `hannZeroTerm δ t (1/2 + i y)` with respect to ordinate `y`
    when both points satisfy `0 < g ≤ ‖1/2 + i y‖`. -/
lemma norm_hannZeroTerm_sub_le_of_lower {δ : ℝ} (hδ : 0 < δ) (t g y₁ y₂ : ℝ)
    (hg : 0 < g)
    (hρ₁_ge : g ≤ ‖(1 / 2 : ℂ) + (y₁ : ℂ) * I‖)
    (hρ₂_ge : g ≤ ‖(1 / 2 : ℂ) + (y₂ : ℂ) * I‖) :
    ‖hannZeroTerm δ t ((1 / 2 : ℂ) + (y₁ : ℂ) * I) -
      hannZeroTerm δ t ((1 / 2 : ℂ) + (y₂ : ℂ) * I)‖ ≤
      Real.exp (t / 2) * Real.exp (δ / 2) * ((|t| + δ) / g + 1 / g ^ 2) * |y₁ - y₂| := by
  set ρ₁ : ℂ := (1 / 2 : ℂ) + (y₁ : ℂ) * I
  set ρ₂ : ℂ := (1 / 2 : ℂ) + (y₂ : ℂ) * I
  set N₁ : ℂ := Complex.exp (ρ₁ * (t : ℂ)) * hannHat δ ρ₁
  set N₂ : ℂ := Complex.exp (ρ₂ * (t : ℂ)) * hannHat δ ρ₂
  have hρ₁_ne : ρ₁ ≠ 0 := by intro h; rw [h, norm_zero] at hρ₁_ge; linarith
  have hρ₂_ne : ρ₂ ≠ 0 := by intro h; rw [h, norm_zero] at hρ₂_ge; linarith
  have hdiff_ρ : ‖ρ₂ - ρ₁‖ = |y₁ - y₂| := by
    have hsub : ρ₂ - ρ₁ = ((y₂ - y₁ : ℝ) : ℂ) * I := by dsimp only [ρ₁, ρ₂]; push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_sub_comm]
  -- Bound `‖N₂‖ ≤ exp((t + δ) / 2)`
  have hN₂ : ‖N₂‖ ≤ Real.exp (t / 2) * Real.exp (δ / 2) := by
    dsimp only [N₂]
    rw [norm_mul, Complex.norm_exp]
    have hre : (ρ₂ * (t : ℂ)).re = t / 2 := by simp [ρ₂]; ring
    rw [hre]
    have hhat := norm_hannHat_le hδ ρ₂
    have hre2 : ρ₂.re = 1 / 2 := by simp [ρ₂]
    rw [hre2, abs_of_pos (by norm_num), show δ * (1 / 2 : ℝ) = δ / 2 by ring] at hhat
    exact mul_le_mul_of_nonneg_left hhat (Real.exp_nonneg _)
  -- Bound `‖N₁ - N₂‖ ≤ exp(t/2) * exp(δ/2) * (|t| + δ) * |y₁ - y₂|` via integral representation
  have hN_diff : ‖N₁ - N₂‖ ≤ Real.exp (t / 2) * Real.exp (δ / 2) * (|t| + δ) * |y₁ - y₂| := by
    have hN_int : ∀ ρ : ℂ, Complex.exp (ρ * (t : ℂ)) * hannHat δ ρ =
        ∫ v in (-δ)..δ, ((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℂ) *
          Complex.exp (ρ * ((t + v : ℝ) : ℂ)) := by
      intro ρ
      unfold hannHat
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext v
      rw [← mul_assoc, mul_comm (Complex.exp (ρ * (t : ℂ))), mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hInt1 : IntervalIntegrable
        (fun v : ℝ => ((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℂ) *
          Complex.exp (ρ₁ * ((t + v : ℝ) : ℂ))) volume (-δ) δ :=
      (by fun_prop : Continuous fun v : ℝ => ((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℂ) *
        Complex.exp (ρ₁ * ((t + v : ℝ) : ℂ))).intervalIntegrable _ _
    have hInt2 : IntervalIntegrable
        (fun v : ℝ => ((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℂ) *
          Complex.exp (ρ₂ * ((t + v : ℝ) : ℂ))) volume (-δ) δ :=
      (by fun_prop : Continuous fun v : ℝ => ((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℂ) *
        Complex.exp (ρ₂ * ((t + v : ℝ) : ℂ))).intervalIntegrable _ _
    have hSub : N₁ - N₂ = ∫ v in (-δ)..δ,
        ((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℂ) *
          (Complex.exp (ρ₁ * ((t + v : ℝ) : ℂ)) - Complex.exp (ρ₂ * ((t + v : ℝ) : ℂ))) := by
      dsimp only [N₁, N₂]
      rw [hN_int ρ₁, hN_int ρ₂, ← intervalIntegral.integral_sub hInt1 hInt2]
      congr 1; ext v; ring
    rw [hSub]
    have hle_int := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := -δ) (b := δ) (by linarith)
      (f := fun v : ℝ => ((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℂ) *
        (Complex.exp (ρ₁ * ((t + v : ℝ) : ℂ)) - Complex.exp (ρ₂ * ((t + v : ℝ) : ℂ))))
    refine hle_int.trans ?_
    set M := Real.exp (t / 2) * Real.exp (δ / 2) * (|t| + δ) * |y₁ - y₂|
    have hMaj : ∫ v in (-δ)..δ,
          ‖((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℂ) *
            (Complex.exp (ρ₁ * ((t + v : ℝ) : ℂ)) - Complex.exp (ρ₂ * ((t + v : ℝ) : ℂ)))‖ ≤
        ∫ v in (-δ)..δ, ((1 + Real.cos (Real.pi * v / δ)) / (2 * δ)) * M := by
      refine intervalIntegral.integral_mono_on (by linarith)
        ((by fun_prop : Continuous fun v : ℝ =>
          ((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℂ) *
            (Complex.exp (ρ₁ * ((t + v : ℝ) : ℂ)) - Complex.exp (ρ₂ * ((t + v : ℝ) : ℂ)))).intervalIntegrable _ _).norm
        ((by fun_prop : Continuous fun v : ℝ => ((1 + Real.cos (Real.pi * v / δ)) / (2 * δ)) * M).intervalIntegrable _ _)
        fun v hv => ?_
      rw [norm_mul]
      have hK_nn : 0 ≤ (1 + Real.cos (Real.pi * v / δ)) / (2 * δ) :=
        div_nonneg (by linarith [Real.neg_one_le_cos (Real.pi * v / δ)]) (by positivity)
      have hK_norm : ‖((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℂ)‖ =
          (1 + Real.cos (Real.pi * v / δ)) / (2 * δ) := by
        have hcast : ((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℂ) =
            (((1 + Real.cos (Real.pi * v / δ)) / (2 * δ) : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hK_nn]
      rw [hK_norm]
      refine mul_le_mul_of_nonneg_left ?_ hK_nn
      have hfac : Complex.exp (ρ₁ * ((t + v : ℝ) : ℂ)) - Complex.exp (ρ₂ * ((t + v : ℝ) : ℂ)) =
          ((Real.exp ((t + v) / 2) : ℝ) : ℂ) *
            (Complex.exp (((y₁ * (t + v) : ℝ) : ℂ) * I) - Complex.exp (((y₂ * (t + v) : ℝ) : ℂ) * I)) := by
        rw [mul_sub, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
        congr 1 <;> (congr 1; dsimp only [ρ₁, ρ₂]; push_cast; ring)
      rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have h1 := norm_exp_I_mul_sub_le (y₁ * (t + v)) (y₂ * (t + v))
      have h2 : |y₁ * (t + v) - y₂ * (t + v)| = |y₁ - y₂| * |t + v| := by
        rw [← sub_mul, abs_mul]
      have h3 : |t + v| ≤ |t| + δ := by
        calc |t + v| ≤ |t| + |v| := abs_add_le _ _
          _ ≤ |t| + δ := add_le_add le_rfl (abs_le.mpr hv)
      have h4 : Real.exp ((t + v) / 2) ≤ Real.exp (t / 2) * Real.exp (δ / 2) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [hv.2])
      have h5 : |y₁ * (t + v) - y₂ * (t + v)| ≤ (|t| + δ) * |y₁ - y₂| := by
        rw [h2, mul_comm]; exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
      calc Real.exp ((t + v) / 2) *
            ‖Complex.exp (((y₁ * (t + v) : ℝ) : ℂ) * I) - Complex.exp (((y₂ * (t + v) : ℝ) : ℂ) * I)‖
          ≤ (Real.exp (t / 2) * Real.exp (δ / 2)) * ((|t| + δ) * |y₁ - y₂|) :=
            mul_le_mul h4 (h1.trans h5) (norm_nonneg _) (by positivity)
        _ = M := by dsimp only [M]; ring
    refine hMaj.trans_eq ?_
    rw [intervalIntegral.integral_mul_const, integral_hannKernel hδ, one_mul]
  -- Combine `N₁/ρ₁ - N₂/ρ₂ = (N₁ - N₂)/ρ₁ + N₂*(ρ₂ - ρ₁)/(ρ₁*ρ₂)`
  change ‖N₁ / ρ₁ - N₂ / ρ₂‖ ≤ _
  have hsplit : N₁ / ρ₁ - N₂ / ρ₂ = (N₁ - N₂) / ρ₁ + N₂ * (ρ₂ - ρ₁) / (ρ₁ * ρ₂) := by
    field_simp [hρ₁_ne, hρ₂_ne]; ring
  rw [hsplit]
  have hinv1 : 1 / ‖ρ₁‖ ≤ 1 / g :=
    one_div_le_one_div_of_le hg hρ₁_ge
  have hinv12 : 1 / (‖ρ₁‖ * ‖ρ₂‖) ≤ 1 / g ^ 2 := by
    rw [sq]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul hρ₁_ge hρ₂_ge hg.le (by positivity))
  calc ‖(N₁ - N₂) / ρ₁ + N₂ * (ρ₂ - ρ₁) / (ρ₁ * ρ₂)‖
      ≤ ‖(N₁ - N₂) / ρ₁‖ + ‖N₂ * (ρ₂ - ρ₁) / (ρ₁ * ρ₂)‖ := norm_add_le _ _
    _ = ‖N₁ - N₂‖ * (1 / ‖ρ₁‖) + ‖N₂‖ * ‖ρ₂ - ρ₁‖ * (1 / (‖ρ₁‖ * ‖ρ₂‖)) := by
        rw [norm_div, norm_div, norm_mul, norm_mul, norm_mul]; simp only [div_eq_mul_inv, one_mul]
    _ ≤ (Real.exp (t / 2) * Real.exp (δ / 2) * (|t| + δ) * |y₁ - y₂|) * (1 / g) +
        (Real.exp (t / 2) * Real.exp (δ / 2)) * |y₁ - y₂| * (1 / g ^ 2) := by
        rw [hdiff_ρ]
        refine add_le_add
          (mul_le_mul hN_diff hinv1 (by positivity) (by positivity))
          (mul_le_mul (mul_le_mul_of_nonneg_right hN₂ (abs_nonneg _)) hinv12 (by positivity) (by positivity))
    _ = Real.exp (t / 2) * Real.exp (δ / 2) * ((|t| + δ) / g + 1 / g ^ 2) * |y₁ - y₂| := by
        ring

/-- Weighted Lipschitz bound when `0 < g ≤ |y₁|` and `g ≤ |y₂|`. -/
lemma norm_hannZeroTerm_sub_le_weighted {δ : ℝ} (hδ : 0 < δ) (t g y₁ y₂ : ℝ)
    (hg : 0 < g) (hy₁ : g ≤ |y₁|) (hy₂ : g ≤ |y₂|) :
    ‖hannZeroTerm δ t ((1 / 2 : ℂ) + (y₁ : ℂ) * I) -
      hannZeroTerm δ t ((1 / 2 : ℂ) + (y₂ : ℂ) * I)‖ ≤
      Real.exp (t / 2) * Real.exp (δ / 2) * ((|t| + δ) / g + 1 / g ^ 2) * |y₁ - y₂| := by
  refine norm_hannZeroTerm_sub_le_of_lower hδ t g y₁ y₂ hg ?_ ?_
  · have h := Complex.abs_im_le_norm ((1 / 2 : ℂ) + (y₁ : ℂ) * I)
    simp only [Complex.add_im, Complex.div_ofNat_im, Complex.one_im, zero_div, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero,
      add_zero, zero_add] at h
    exact hy₁.trans h
  · have h := Complex.abs_im_le_norm ((1 / 2 : ℂ) + (y₂ : ℂ) * I)
    simp only [Complex.add_im, Complex.div_ofNat_im, Complex.one_im, zero_div, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero,
      add_zero, zero_add] at h
    exact hy₂.trans h

/-- Lipschitz continuity of `hannZeroTerm δ t (1/2 + i y)` with respect to ordinate `y`. -/
lemma norm_hannZeroTerm_sub_le {δ : ℝ} (hδ : 0 < δ) (t y₁ y₂ : ℝ) :
    ‖hannZeroTerm δ t ((1 / 2 : ℂ) + (y₁ : ℂ) * I) -
      hannZeroTerm δ t ((1 / 2 : ℂ) + (y₂ : ℂ) * I)‖ ≤
      Real.exp (t / 2) * Real.exp (δ / 2) * (2 * (|t| + δ) + 4) * |y₁ - y₂| := by
  have h1 : (1 / 2 : ℝ) ≤ ‖(1 / 2 : ℂ) + (y₁ : ℂ) * I‖ := by
    have h := Complex.abs_re_le_norm ((1 / 2 : ℂ) + (y₁ : ℂ) * I)
    have hre : ((1 / 2 : ℂ) + (y₁ : ℂ) * I).re = 1 / 2 := by simp
    rw [hre, abs_of_pos (by norm_num)] at h; exact h
  have h2 : (1 / 2 : ℝ) ≤ ‖(1 / 2 : ℂ) + (y₂ : ℂ) * I‖ := by
    have h := Complex.abs_re_le_norm ((1 / 2 : ℂ) + (y₂ : ℂ) * I)
    have hre : ((1 / 2 : ℂ) + (y₂ : ℂ) * I).re = 1 / 2 := by simp
    rw [hre, abs_of_pos (by norm_num)] at h; exact h
  have hb := norm_hannZeroTerm_sub_le_of_lower hδ t (1 / 2) y₁ y₂ (by norm_num) h1 h2
  refine hb.trans_eq ?_; ring

/-- Exact Lipschitz bound on `hannBoxSum δ t boxes` with respect to `t` (for grid verification). -/
theorem abs_hannBoxSum_sub_le (δ t₁ t₂ : ℝ) (boxes : List Buthe.ZeroBox) :
    |hannBoxSum δ t₁ boxes - hannBoxSum δ t₂ boxes| ≤
      (2 * (boxes.map fun b =>
          (b.multiplicity : ℝ) * ‖hannHat δ ((1 / 2 : ℂ) + (boxMid b : ℂ) * I)‖).sum) * |t₁ - t₂| := by
  unfold hannBoxSum
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  induction boxes with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hsplit : ((b.multiplicity : ℝ) * hannBoxTerm δ t₁ (boxMid b) +
          (bs.map fun b => (b.multiplicity : ℝ) * hannBoxTerm δ t₁ (boxMid b)).sum) -
        ((b.multiplicity : ℝ) * hannBoxTerm δ t₂ (boxMid b) +
          (bs.map fun b => (b.multiplicity : ℝ) * hannBoxTerm δ t₂ (boxMid b)).sum) =
        (b.multiplicity : ℝ) * (hannBoxTerm δ t₁ (boxMid b) - hannBoxTerm δ t₂ (boxMid b)) +
        ((bs.map fun b => (b.multiplicity : ℝ) * hannBoxTerm δ t₁ (boxMid b)).sum -
          (bs.map fun b => (b.multiplicity : ℝ) * hannBoxTerm δ t₂ (boxMid b)).sum) := by ring
    rw [hsplit]
    have hhead : |(b.multiplicity : ℝ) * (hannBoxTerm δ t₁ (boxMid b) - hannBoxTerm δ t₂ (boxMid b))| ≤
        (b.multiplicity : ℝ) * ‖hannHat δ ((1 / 2 : ℂ) + (boxMid b : ℂ) * I)‖ * |t₁ - t₂| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      set γ := boxMid b
      set ρ : ℂ := (1 / 2 : ℂ) + (γ : ℂ) * I
      have hterm : hannBoxTerm δ t₁ γ - hannBoxTerm δ t₂ γ =
          ((Complex.exp (((γ * t₁ : ℝ) : ℂ) * I) - Complex.exp (((γ * t₂ : ℝ) : ℂ) * I)) *
            hannHat δ ρ / ρ).re := by
        unfold hannBoxTerm
        rw [← Complex.sub_re]; congr 1; ring
      rw [hterm]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_div, norm_mul]
      have h1 := norm_exp_I_mul_sub_le (γ * t₁) (γ * t₂)
      have h2 : |γ * t₁ - γ * t₂| = |γ| * |t₁ - t₂| := by rw [← mul_sub, abs_mul]
      have hγ_le : |γ| ≤ ‖ρ‖ := by
        have h := Complex.abs_im_le_norm ρ
        simpa [ρ] using h
      have hρ_pos : 0 < ‖ρ‖ := by
        have h := Complex.abs_re_le_norm ρ
        have hre : ρ.re = 1 / 2 := by simp [ρ]
        rw [hre, abs_of_pos (by norm_num)] at h; linarith
      calc ‖Complex.exp (((γ * t₁ : ℝ) : ℂ) * I) - Complex.exp (((γ * t₂ : ℝ) : ℂ) * I)‖ *
            ‖hannHat δ ρ‖ / ‖ρ‖
          ≤ (|γ| * |t₁ - t₂|) * ‖hannHat δ ρ‖ / ‖ρ‖ := by
            rw [← h2]; gcongr
        _ = ‖hannHat δ ρ‖ * |t₁ - t₂| * (|γ| / ‖ρ‖) := by ring
        _ ≤ ‖hannHat δ ρ‖ * |t₁ - t₂| * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (div_le_one hρ_pos).mpr hγ_le
        _ = ‖hannHat δ ρ‖ * |t₁ - t₂| := mul_one _
    calc |(b.multiplicity : ℝ) * (hannBoxTerm δ t₁ (boxMid b) - hannBoxTerm δ t₂ (boxMid b)) + _|
        ≤ |(b.multiplicity : ℝ) * (hannBoxTerm δ t₁ (boxMid b) - hannBoxTerm δ t₂ (boxMid b))| +
          |(bs.map fun b => (b.multiplicity : ℝ) * hannBoxTerm δ t₁ (boxMid b)).sum -
            (bs.map fun b => (b.multiplicity : ℝ) * hannBoxTerm δ t₂ (boxMid b)).sum| :=
          abs_add_le _ _
      _ ≤ (b.multiplicity : ℝ) * ‖hannHat δ ((1 / 2 : ℂ) + (boxMid b : ℂ) * I)‖ * |t₁ - t₂| +
          (bs.map fun b => (b.multiplicity : ℝ) *
            ‖hannHat δ ((1 / 2 : ℂ) + (boxMid b : ℂ) * I)‖).sum * |t₁ - t₂| :=
          add_le_add hhead ih
      _ = _ := by ring

private lemma pairwise_rel_or_symm {α : Type*} {R : α → α → Prop} {l : List α}
    (hp : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    R a b ∨ R b a := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at hp
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hne
      · exact Or.inl (hp.1 b hb')
    · rcases hb with rfl | hb'
      · exact Or.inr (hp.1 a ha')
      · exact ih hp.2 ha' hb'

/-- Match the finite low-height sum `∑_{i ∈ zerosUpTo H} hannZeroTerm δ t (ρᵢ)` against
    `Real.exp (t / 2) * hannBoxSum δ t boxes` up to the `2⁻⁶⁵` midpoint error. -/
theorem hann_finite_sum_sub_boxes_le {δ : ℝ} (hδ : 0 < δ) {t Tmax : ℝ} (ht : |t| ≤ Tmax)
    {H : ℕ} {boxes : List Buthe.ZeroBox} (hval : Buthe.ValidZeroList 0 H boxes) :
    |(∑ i ∈ zerosUpTo (H : ℝ), hannZeroTerm δ t (riemannXiZeros i)).re -
      Real.exp (t / 2) * hannBoxSum δ t boxes| ≤
      Real.exp (t / 2) * hannMidErrConst δ boxes Tmax := by
  classical
  obtain ⟨hcrit, hpair, hbox, hcov⟩ := hval
  -- 1. `boxes.Nodup`
  have hnodup : boxes.Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    exact hpair.imp_of_mem fun {a b} ha _ hlt heq => by
      subst heq
      have := (hbox a ha).1
      linarith
  -- 2. Split `zerosUpTo H` into `I_pos` (`Im > 0`) and `I_neg` (`Im < 0`) via conjugation
  set I_pos := (zerosUpTo (H : ℝ)).filter (fun i => 0 < (riemannXiZeros i).im)
  set I_neg := (zerosUpTo (H : ℝ)).filter (fun i => (riemannXiZeros i).im < 0)
  have hdisj : Disjoint I_pos I_neg := by
    rw [Finset.disjoint_left]; intro i h1 h2
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hun : zerosUpTo (H : ℝ) = I_pos ∪ I_neg := by
    ext i
    simp only [I_pos, I_neg, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hi
      rcases lt_or_gt_of_ne (riemannXiZeros_im_ne_zero i) with hlt | hgt
      · exact Or.inr ⟨hi, hlt⟩
      · exact Or.inl ⟨hi, hgt⟩
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
  obtain ⟨e, he⟩ := exists_equiv_riemannXiZeros_conj
  have hI_neg_eq : I_neg = I_pos.image e := by
    ext j
    simp only [I_pos, I_neg, Finset.mem_image, Finset.mem_filter, mem_zerosUpTo]
    constructor
    · rintro ⟨hab, hneg⟩
      refine ⟨e.symm j, ⟨?_, ?_⟩, e.apply_symm_apply j⟩
      · have heq := he (e.symm j)
        rw [e.apply_symm_apply] at heq
        have him : (riemannXiZeros (e.symm j)).im = -(riemannXiZeros j).im := by
          have := congrArg Complex.im heq; simp at this; linarith
        rw [him, abs_neg]; exact hab
      · have heq := he (e.symm j)
        rw [e.apply_symm_apply] at heq
        have him : (riemannXiZeros (e.symm j)).im = -(riemannXiZeros j).im := by
          have := congrArg Complex.im heq; simp at this; linarith
        linarith
    · rintro ⟨i, ⟨hab, hpos⟩, rfl⟩
      rw [he i, Complex.conj_im, abs_neg]
      exact ⟨hab, by linarith⟩
  have hRe_eq : (∑ i ∈ zerosUpTo (H : ℝ), hannZeroTerm δ t (riemannXiZeros i)).re =
      2 * ∑ i ∈ I_pos, (hannZeroTerm δ t (riemannXiZeros i)).re := by
    rw [hun, Finset.sum_union hdisj, Complex.add_re, hI_neg_eq,
      Finset.sum_image (fun _ _ _ _ h => e.injective h), Complex.re_sum, Complex.re_sum]
    have hconj : ∑ i ∈ I_pos, (hannZeroTerm δ t (riemannXiZeros (e i))).re =
        ∑ i ∈ I_pos, (hannZeroTerm δ t (riemannXiZeros i)).re := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [he i, hannZeroTerm_conj, Complex.conj_re]
    rw [hconj]; ring
  -- 3. Group `I_pos` fiberwise over `Z_pos := I_pos.image riemannXiZeros`
  set Z_pos : Finset ℂ := I_pos.image riemannXiZeros
  have hmem_Ipos : ∀ i, i ∈ I_pos ↔ 0 < (riemannXiZeros i).im ∧ (riemannXiZeros i).im ≤ (H : ℝ) := by
    intro i
    simp only [I_pos, Finset.mem_filter, mem_zerosUpTo]
    constructor
    · rintro ⟨hab, hpos⟩; rw [abs_of_pos hpos] at hab; exact ⟨hpos, hab⟩
    · rintro ⟨hpos, hle⟩; exact ⟨by rw [abs_of_pos hpos]; exact hle, hpos⟩
  have hmem_Zpos : ∀ z : ℂ, z ∈ Z_pos ↔ Buthe.IsZeroInBand 0 H z := by
    intro z
    simp only [Z_pos, Finset.mem_image, hmem_Ipos, Buthe.IsZeroInBand, Nat.cast_zero]
    constructor
    · rintro ⟨i, ⟨h0, hH⟩, rfl⟩
      exact ⟨riemannXiZeros_re_pos i, riemannXiZeros_re_lt_one i, h0, hH, riemannXiZeros_zeta_eq_zero i⟩
    · rintro ⟨hre0, hre1, h0, hH, hζ0⟩
      have hξ0 : riemannXi z = 0 := (riemannXi_eq_zero_iff hre0 hre1).mpr hζ0
      have hord_pos : 0 < (MeromorphicOn.divisor riemannXi ⊤ z).toNat := by
        rw [divisor_eq_analyticOrderNatAt analyticOnNhd_riemannXi]
        simp only [Int.toNat_natCast]
        have hne0 : analyticOrderAt riemannXi z ≠ 0 :=
          ((analyticOnNhd_riemannXi z (Set.mem_univ _)).analyticOrderAt_ne_zero).mpr hξ0
        have hnetop : analyticOrderAt riemannXi z ≠ ⊤ := by
          rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z
            (fun w => analyticOnNhd_riemannXi w (Set.mem_univ w))]
          intro h; have := congrFun h 0; rw [riemannXi_zero] at this; norm_num at this
        have hcast := Nat.cast_analyticOrderNatAt hnetop
        by_contra h0'; push Not at h0'
        have hz0 : analyticOrderNatAt riemannXi z = 0 := Nat.eq_zero_of_le_zero h0'
        rw [hz0, Nat.cast_zero] at hcast; exact hne0 hcast.symm
      have hsupp : z ∈ (MeromorphicOn.divisor riemannXi ⊤).support := by
        rw [Function.mem_support]; intro h0'; rw [h0'] at hord_pos; simp at hord_pos
      exact ⟨⟨⟨z, hsupp⟩, ⟨0, hord_pos⟩⟩, ⟨h0, hH⟩, rfl⟩
  have hFiber : ∑ i ∈ I_pos, (hannZeroTerm δ t (riemannXiZeros i)).re =
      ∑ z ∈ Z_pos, ((MeromorphicOn.divisor riemannXi ⊤ z).toNat : ℝ) * (hannZeroTerm δ t z).re := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := riemannXiZeros) (t := Z_pos)
      (fun i hi => Finset.mem_image_of_mem _ hi)]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hcongr : ∑ i ∈ I_pos.filter (fun i => riemannXiZeros i = z),
          (hannZeroTerm δ t (riemannXiZeros i)).re =
        ((I_pos.filter (fun i => riemannXiZeros i = z)).card : ℝ) * (hannZeroTerm δ t z).re := by
      have h1 : ∑ i ∈ I_pos.filter (fun i => riemannXiZeros i = z),
            (hannZeroTerm δ t (riemannXiZeros i)).re =
          ∑ _i ∈ I_pos.filter (fun i => riemannXiZeros i = z), (hannZeroTerm δ t z).re :=
        Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      rw [h1, Finset.sum_const, nsmul_eq_mul]
    rw [hcongr]
    congr 1
    have hcard_z : (I_pos.filter (fun i => riemannXiZeros i = z)).card =
        (MeromorphicOn.divisor riemannXi ⊤ z).toNat := by
      rw [← ncard_setOf_riemannXiZeros_eq z]
      have hfin_z := finite_setOf_riemannXiZeros_eq z
      rw [Set.ncard_eq_toFinset_card _ hfin_z]
      congr 1; ext i
      simp only [Finset.mem_filter, hmem_Ipos, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      constructor
      · exact fun h => h.2
      · intro heq
        have hband := (hmem_Zpos z).mp hz
        refine ⟨?_, heq⟩
        rw [heq]; exact ⟨by simpa using hband.2.2.1, hband.2.2.2.1⟩
    exact_mod_cast hcard_z
  -- 4. Biject `boxes.toFinset` onto `Z_pos` via the unique zero `zOfBox b` inside each box
  let zOfBox : (b : Buthe.ZeroBox) → b ∈ boxes.toFinset → ℂ :=
    fun b hb => Classical.choose (hbox b (List.mem_toFinset.mp hb)).2.2.2.1
  have hzOfBox_spec : ∀ b (hb : b ∈ boxes.toFinset),
      Buthe.IsZeroInBand 0 H (zOfBox b hb) ∧ b.contains (zOfBox b hb) :=
    fun b hb => (Classical.choose_spec (hbox b (List.mem_toFinset.mp hb)).2.2.2.1).1
  have hzOfBox_mult : ∀ b (hb : b ∈ boxes.toFinset),
      (MeromorphicOn.divisor riemannXi ⊤ (zOfBox b hb)).toNat = b.multiplicity := by
    intro b hb
    set z := zOfBox b hb
    have ⟨hband, hcont⟩ := hzOfBox_spec b hb
    have hordζ : analyticOrderAt riemannZeta z = b.multiplicity :=
      (hbox b (List.mem_toFinset.mp hb)).2.2.2.2 z hband hcont
    have hAnζ : AnalyticAt ℂ riemannZeta z := by
      have hOpen : DifferentiableOn ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
        fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
      refine hOpen.analyticAt (isOpen_compl_singleton.mem_nhds ?_)
      intro h1
      have h1' : zOfBox b hb = 1 := Set.mem_singleton_iff.mp h1
      have hre1 : (zOfBox b hb).re = 1 := by rw [h1']; simp
      linarith [hband.2.1]
    have hmer : meromorphicOrderAt riemannXi z = (b.multiplicity : ℤ) := by
      rw [meromorphicOrderAt_riemannXi_eq_riemannZeta hband.1 hband.2.1,
        hAnζ.meromorphicOrderAt_eq, hordζ]
      simp
    rw [Set.top_eq_univ, MeromorphicOn.divisor_apply analyticOnNhd_riemannXi.meromorphicOn (Set.mem_univ z), hmer]
    simp
  have hBij : ∑ z ∈ Z_pos, ((MeromorphicOn.divisor riemannXi ⊤ z).toNat : ℝ) * (hannZeroTerm δ t z).re =
      ∑ b ∈ boxes.toFinset.attach,
        (b.1.multiplicity : ℝ) * (hannZeroTerm δ t (zOfBox b.1 b.2)).re := by
    symm
    refine Finset.sum_bij (fun b _ => zOfBox b.1 b.2) ?_ ?_ ?_ ?_
    · intro b _
      exact (hmem_Zpos _).mpr (hzOfBox_spec b.1 b.2).1
    · intro b₁ _ b₂ _ heq
      apply Subtype.ext
      by_contra hne
      have hc1 : b₁.1.contains (zOfBox b₁.1 b₁.2) := (hzOfBox_spec b₁.1 b₁.2).2
      have hc2 : b₂.1.contains (zOfBox b₁.1 b₁.2) := heq ▸ (hzOfBox_spec b₂.1 b₂.2).2
      rcases pairwise_rel_or_symm hpair (List.mem_toFinset.mp b₁.2)
          (List.mem_toFinset.mp b₂.2) hne with h12 | h21
      · have h12r : (b₁.1.upper : ℝ) < (b₂.1.lower : ℝ) := by exact_mod_cast h12
        linarith [hc1.2, hc2.1]
      · have h21r : (b₂.1.upper : ℝ) < (b₁.1.lower : ℝ) := by exact_mod_cast h21
        linarith [hc2.2, hc1.1]
    · intro z hz
      have hband : Buthe.IsZeroInBand 0 H z := (hmem_Zpos z).mp hz
      obtain ⟨b, hb_mem, hb_cont⟩ := hcov z hband
      have hb_fin : b ∈ boxes.toFinset := List.mem_toFinset.mpr hb_mem
      refine ⟨⟨b, hb_fin⟩, Finset.mem_attach _ _, ?_⟩
      exact ((Classical.choose_spec (hbox b hb_mem).2.2.2.1).2 z ⟨hband, hb_cont⟩).symm
    · intro b _
      rw [hzOfBox_mult b.1 b.2]
  -- 5. Rewrite `hannBoxSum` over `boxes.toFinset.attach` and apply `norm_hannZeroTerm_sub_le`
  have hBoxSum_eq : Real.exp (t / 2) * hannBoxSum δ t boxes =
      2 * ∑ b ∈ boxes.toFinset.attach,
        (b.1.multiplicity : ℝ) * (hannZeroTerm δ t ((1 / 2 : ℂ) + (boxMid b.1 : ℂ) * I)).re := by
    unfold hannBoxSum
    have h1 : (boxes.map fun b => (b.multiplicity : ℝ) * hannBoxTerm δ t (boxMid b)).sum =
        ∑ b ∈ boxes.toFinset, (b.multiplicity : ℝ) * hannBoxTerm δ t (boxMid b) :=
      (List.sum_toFinset _ hnodup).symm
    rw [h1, ← Finset.sum_attach (s := boxes.toFinset)]
    have hmul : Real.exp (t / 2) * (2 * ∑ x ∈ boxes.toFinset.attach,
          (x.1.multiplicity : ℝ) * hannBoxTerm δ t (boxMid x.1)) =
        2 * ∑ x ∈ boxes.toFinset.attach,
          (x.1.multiplicity : ℝ) * (Real.exp (t / 2) * hannBoxTerm δ t (boxMid x.1)) := by
      rw [← mul_assoc, mul_comm (Real.exp (t / 2)) 2, mul_assoc, Finset.mul_sum]
      exact congrArg (2 * ·) (Finset.sum_congr rfl fun x _ => by ring)
    rw [hmul]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hannZeroTerm_re_half]
  have hMultSum : (boxes.map fun b => (b.multiplicity : ℝ)).sum =
      ∑ x ∈ boxes.toFinset.attach, (x.1.multiplicity : ℝ) := by
    rw [← List.sum_toFinset _ hnodup, ← Finset.sum_attach]
  rw [hRe_eq, hFiber, hBij, hBoxSum_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)).trans ?_
  have hterm_le : ∀ x ∈ boxes.toFinset.attach,
      |(x.1.multiplicity : ℝ) * (hannZeroTerm δ t (zOfBox x.1 x.2)).re -
        (x.1.multiplicity : ℝ) * (hannZeroTerm δ t ((1 / 2 : ℂ) + (boxMid x.1 : ℂ) * I)).re| ≤
      (x.1.multiplicity : ℝ) *
        (Real.exp (t / 2) * Real.exp (δ / 2) * (2 * (Tmax + δ) + 4) * (1 / (2 : ℝ) ^ 65)) := by
    intro x _
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    set z := zOfBox x.1 x.2
    have ⟨hband, hcont⟩ := hzOfBox_spec x.1 x.2
    have hz_re : z.re = 1 / 2 := hcrit z hband
    have hz_eq : z = (1 / 2 : ℂ) + (z.im : ℂ) * I := by
      apply Complex.ext <;> simp [hz_re]
    rw [hz_eq, ← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans ((norm_hannZeroTerm_sub_le hδ t z.im (boxMid x.1)).trans ?_)
    have hwid : (x.1.upper : ℝ) - (x.1.lower : ℝ) ≤ 1 / (2 : ℝ) ^ 64 := by
      have hq := (hbox x.1 (List.mem_toFinset.mp x.2)).2.1
      have hr : ((x.1.upper - x.1.lower : ℚ) : ℝ) ≤ ((1 / 2 ^ 64 : ℚ) : ℝ) := by exact_mod_cast hq
      push_cast at hr; exact hr
    have hmid_eq : boxMid x.1 = ((x.1.lower : ℝ) + (x.1.upper : ℝ)) / 2 := by
      unfold boxMid; push_cast; ring
    have hdist : |z.im - boxMid x.1| ≤ 1 / (2 : ℝ) ^ 65 := by
      rw [hmid_eq, abs_le]
      constructor <;> linarith [hcont.1, hcont.2, hwid]
    have hTmax_nn : 0 ≤ Tmax := le_trans (abs_nonneg t) ht
    have hT : 2 * (|t| + δ) + 4 ≤ 2 * (Tmax + δ) + 4 := by linarith
    have h1 := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ Real.exp (t / 2) * Real.exp (δ / 2))
    exact mul_le_mul h1 hdist (abs_nonneg _) (by positivity)
  calc 2 * ∑ x ∈ boxes.toFinset.attach,
        |(x.1.multiplicity : ℝ) * (hannZeroTerm δ t (zOfBox x.1 x.2)).re -
          (x.1.multiplicity : ℝ) * (hannZeroTerm δ t ((1 / 2 : ℂ) + (boxMid x.1 : ℂ) * I)).re|
      ≤ 2 * ∑ x ∈ boxes.toFinset.attach,
          (x.1.multiplicity : ℝ) *
            (Real.exp (t / 2) * Real.exp (δ / 2) * (2 * (Tmax + δ) + 4) * (1 / (2 : ℝ) ^ 65)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by norm_num)
    _ = Real.exp (t / 2) * hannMidErrConst δ boxes Tmax := by
        rw [← Finset.sum_mul, ← hMultSum]
        unfold hannMidErrConst; ring

/-- **Master Stage-3 Full-RH Theorem**:
    Given OpenAI Family 384 (via `Stage3ContourBounds`) and ANY certified Stage-2 zero isolation
    list `Buthe.ValidZeroList 0 H boxes` (`H ≥ 530`), reduces `Buthe.PsiBoundOn lo hi` to a pure
    finite inequality on the midpoint sum `hannBoxSum δ (log x ± δ) boxes`! -/
theorem psiBoundOn_of_validZeroList_OAI_RH
    {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 10)
    {H : ℕ} (hH : 530 ≤ (H : ℝ)) (hκ : Real.pi ^ 2 + δ ^ 2 / 4 < (δ * (H : ℝ)) ^ 2)
    {boxes : List Buthe.ZeroBox} (hval : Buthe.ValidZeroList 0 H boxes)
    {lo hi : ℕ} (hlo : 1 ≤ lo)
    (hBound : ∀ x : ℝ, (lo : ℝ) < x → x ≤ (hi : ℝ) →
      let t := Real.log x
      let Tmax := max |Real.log (lo : ℝ) - δ| |Real.log (hi : ℝ) + δ|
      let tailE := hannTailConst δ H + hannMidErrConst δ boxes Tmax
      Real.sqrt x * (Real.exp δ * (hannHat δ 1).re - 1) -
          Real.exp (δ / 2) * hannBoxSum δ (t + δ) boxes +
          Real.exp (δ / 2) * tailE + 2 / Real.sqrt x +
          Real.exp (-(3 / 2 : ℝ) * δ) * leftEdgeConst δ / x ^ 2 ≤ 47 / 50 ∧
      Real.sqrt x * (1 - Real.exp (-δ) * (hannHat δ 1).re) +
          Real.exp (-(δ / 2)) * hannBoxSum δ (t - δ) boxes +
          Real.exp (-(δ / 2)) * tailE + 2 / Real.sqrt x +
          Real.exp ((3 / 2 : ℝ) * δ) * leftEdgeConst δ / x ^ 2 ≤ 47 / 50) :
    Buthe.PsiBoundOn lo hi := by
  intro x hlo_x hx_hi
  have hlo1 : (1 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  set t : ℝ := Real.log x
  set Tmax : ℝ := max |Real.log (lo : ℝ) - δ| |Real.log (hi : ℝ) + δ|
  set tailE : ℝ := hannTailConst δ H + hannMidErrConst δ boxes Tmax
  -- Helper: smoothed explicit formula error at any `u` with `|u| ≤ Tmax`
  have hEF_real : ∀ u : ℝ, |u| ≤ Tmax →
      |psiSmooth δ u - Real.exp u * (hannHat δ 1).re + Real.exp (u / 2) * hannBoxSum δ u boxes| ≤
        2 + Real.exp (-(3 / 2 : ℝ) * u) * leftEdgeConst δ + Real.exp (u / 2) * tailE := by
    intro u hu
    have hMain := explicit_formula_hann_OAI_RH hδ hδ_le u
    have hSplit := (summable_hannZeroTerm hδ u).sum_add_tsum_subtype_compl (zerosUpTo (H : ℝ))
    have hTail := norm_hann_zero_tail_le (t := u) hδ hH hκ
    have hMid := hann_finite_sum_sub_boxes_le hδ hu hval
    have hRe_main : |psiSmooth δ u - Real.exp u * (hannHat δ 1).re +
          (∑' i : RiemannXiZerosIndex, hannZeroTerm δ u (riemannXiZeros i)).re| ≤
        2 + Real.exp (-(3 / 2 : ℝ) * u) * leftEdgeConst δ := by
      refine le_trans ?_ hMain
      have hre : ((psiSmooth δ u : ℂ) - Complex.exp (u : ℂ) * hannHat δ 1 +
            ∑' i : RiemannXiZerosIndex, hannZeroTerm δ u (riemannXiZeros i)).re =
          psiSmooth δ u - Real.exp u * (hannHat δ 1).re +
            (∑' i : RiemannXiZerosIndex, hannZeroTerm δ u (riemannXiZeros i)).re := by
        rw [← Complex.ofReal_exp]
        simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      rw [← hre]; exact Complex.abs_re_le_norm _
    have hRe_split : (∑' i : RiemannXiZerosIndex, hannZeroTerm δ u (riemannXiZeros i)).re =
        (∑ i ∈ zerosUpTo (H : ℝ), hannZeroTerm δ u (riemannXiZeros i)).re +
          (∑' i : {i : RiemannXiZerosIndex // i ∉ zerosUpTo (H : ℝ)},
            hannZeroTerm δ u (riemannXiZeros i.1)).re := by
      rw [← hSplit, Complex.add_re]
    have hRe_tail : |(∑' i : {i : RiemannXiZerosIndex // i ∉ zerosUpTo (H : ℝ)},
          hannZeroTerm δ u (riemannXiZeros i.1)).re| ≤ Real.exp (u / 2) * hannTailConst δ H :=
      (Complex.abs_re_le_norm _).trans hTail
    have hRea : psiSmooth δ u - Real.exp u * (hannHat δ 1).re + Real.exp (u / 2) * hannBoxSum δ u boxes =
        (psiSmooth δ u - Real.exp u * (hannHat δ 1).re +
          (∑' i : RiemannXiZerosIndex, hannZeroTerm δ u (riemannXiZeros i)).re) -
        ((∑ i ∈ zerosUpTo (H : ℝ), hannZeroTerm δ u (riemannXiZeros i)).re -
          Real.exp (u / 2) * hannBoxSum δ u boxes) -
        (∑' i : {i : RiemannXiZerosIndex // i ∉ zerosUpTo (H : ℝ)},
          hannZeroTerm δ u (riemannXiZeros i.1)).re := by
      rw [hRe_split]; ring
    rw [hRea]
    have htri := abs_sub_le
      ((psiSmooth δ u - Real.exp u * (hannHat δ 1).re +
          (∑' i : RiemannXiZerosIndex, hannZeroTerm δ u (riemannXiZeros i)).re) -
        ((∑ i ∈ zerosUpTo (H : ℝ), hannZeroTerm δ u (riemannXiZeros i)).re -
          Real.exp (u / 2) * hannBoxSum δ u boxes))
      0
      (∑' i : {i : RiemannXiZerosIndex // i ∉ zerosUpTo (H : ℝ)},
          hannZeroTerm δ u (riemannXiZeros i.1)).re
    have htri2 := abs_sub_le
      (psiSmooth δ u - Real.exp u * (hannHat δ 1).re +
          (∑' i : RiemannXiZerosIndex, hannZeroTerm δ u (riemannXiZeros i)).re)
      0
      ((∑ i ∈ zerosUpTo (H : ℝ), hannZeroTerm δ u (riemannXiZeros i)).re -
          Real.exp (u / 2) * hannBoxSum δ u boxes)
    simp only [sub_zero, zero_sub, abs_neg] at htri htri2
    have htailE_eq : Real.exp (u / 2) * tailE =
        Real.exp (u / 2) * hannTailConst δ H + Real.exp (u / 2) * hannMidErrConst δ boxes Tmax := by
      dsimp only [tailE]; ring
    linarith
  -- Bounds `|t + δ| ≤ Tmax` and `|t - δ| ≤ Tmax`
  have ht_lo : Real.log (lo : ℝ) ≤ t := Real.log_le_log (by linarith) hlo_x.le
  have ht_hi : t ≤ Real.log (hi : ℝ) := Real.log_le_log hx_pos hx_hi
  have htp_le : |t + δ| ≤ Tmax := by
    rw [abs_le]
    have h1 : Real.log (lo : ℝ) - δ ≤ t + δ := by linarith
    have h2 : t + δ ≤ Real.log (hi : ℝ) + δ := by linarith
    constructor
    · linarith [neg_abs_le (Real.log (lo : ℝ) - δ), le_max_left |Real.log (lo : ℝ) - δ| |Real.log (hi : ℝ) + δ|]
    · linarith [le_abs_self (Real.log (hi : ℝ) + δ), le_max_right |Real.log (lo : ℝ) - δ| |Real.log (hi : ℝ) + δ|]
  have htm_le : |t - δ| ≤ Tmax := by
    rw [abs_le]
    have h1 : Real.log (lo : ℝ) - δ ≤ t - δ := by linarith
    have h2 : t - δ ≤ Real.log (hi : ℝ) + δ := by linarith
    constructor
    · linarith [neg_abs_le (Real.log (lo : ℝ) - δ), le_max_left |Real.log (lo : ℝ) - δ| |Real.log (hi : ℝ) + δ|]
    · linarith [le_abs_self (Real.log (hi : ℝ) + δ), le_max_right |Real.log (lo : ℝ) - δ| |Real.log (hi : ℝ) + δ|]
  -- Useful exponential identities for `t = log x`
  have hexp_t : Real.exp t = x := Real.exp_log hx_pos
  have hexp_half : Real.exp (t / 2) = Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos]; congr 1; dsimp only [t]; ring
  have hexp_tp : Real.exp (t + δ) = x * Real.exp δ := by rw [Real.exp_add, hexp_t]
  have hexp_tm : Real.exp (t - δ) = x * Real.exp (-δ) := by rw [sub_eq_add_neg, Real.exp_add, hexp_t]
  have hexp_tp2 : Real.exp ((t + δ) / 2) = Real.sqrt x * Real.exp (δ / 2) := by
    rw [add_div, Real.exp_add, hexp_half]
  have hexp_tm2 : Real.exp ((t - δ) / 2) = Real.sqrt x * Real.exp (-(δ / 2)) := by
    rw [sub_div, sub_eq_add_neg, Real.exp_add, hexp_half]
  have hexp_32 : Real.exp (-(3 / 2 : ℝ) * t) = Real.sqrt x / x ^ 2 := by
    have hmul : Real.exp (-(3 / 2 : ℝ) * t) * x ^ 2 = Real.sqrt x := by
      have hx2 : x ^ 2 = Real.exp (2 * t) := by
        rw [show (2 : ℝ) * t = t + t by ring, Real.exp_add, hexp_t]; ring
      rw [hx2, ← Real.exp_add, show -(3 / 2 : ℝ) * t + 2 * t = t / 2 by ring, hexp_half]
    rw [eq_div_iff (pow_ne_zero 2 hx_pos.ne')]
    exact hmul
  have hexp_32p : Real.exp (-(3 / 2 : ℝ) * (t + δ)) =
      Real.sqrt x * (Real.exp (-(3 / 2 : ℝ) * δ) / x ^ 2) := by
    rw [mul_add, Real.exp_add, hexp_32]; ring
  have hexp_32m : Real.exp (-(3 / 2 : ℝ) * (t - δ)) =
      Real.sqrt x * (Real.exp ((3 / 2 : ℝ) * δ) / x ^ 2) := by
    rw [show -(3 / 2 : ℝ) * (t - δ) = -(3 / 2 : ℝ) * t + (3 / 2 : ℝ) * δ by ring,
      Real.exp_add, hexp_32]; ring
  -- Combine `psiSmooth_sandwich`, `hEF_real` at `t ± δ`, and `hBound`!
  obtain ⟨hSandLo, hSandHi⟩ := psiSmooth_sandwich hδ hx1
  obtain ⟨hUp, hDn⟩ := hBound x hlo_x hx_hi
  have hEFp := (abs_le.mp (hEF_real (t + δ) htp_le)).2
  have hEFm := (abs_le.mp (hEF_real (t - δ) htm_le)).1
  rw [hexp_tp, hexp_tp2, hexp_32p] at hEFp
  rw [hexp_tm, hexp_tm2, hexp_32m] at hEFm
  have hsq_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
  rw [abs_le]
  constructor
  · -- Lower bound: `-(47/50) * √x ≤ ψ(x) - x`
    have hdn_mul := mul_le_mul_of_nonneg_left hDn hsq_pos.le
    have hmul_lhs : Real.sqrt x * (Real.sqrt x * (1 - Real.exp (-δ) * (hannHat δ 1).re) +
          Real.exp (-(δ / 2)) * hannBoxSum δ (t - δ) boxes +
          Real.exp (-(δ / 2)) * tailE + 2 / Real.sqrt x +
          Real.exp ((3 / 2 : ℝ) * δ) * leftEdgeConst δ / x ^ 2) =
        x - x * Real.exp (-δ) * (hannHat δ 1).re +
          Real.sqrt x * Real.exp (-(δ / 2)) * hannBoxSum δ (t - δ) boxes +
          Real.sqrt x * Real.exp (-(δ / 2)) * tailE + 2 +
          Real.sqrt x * (Real.exp ((3 / 2 : ℝ) * δ) / x ^ 2) * leftEdgeConst δ := by
      have h2 : Real.sqrt x * (2 / Real.sqrt x) = 2 := by field_simp [hsq_pos.ne']
      calc Real.sqrt x * (Real.sqrt x * (1 - Real.exp (-δ) * (hannHat δ 1).re) +
              Real.exp (-(δ / 2)) * hannBoxSum δ (t - δ) boxes +
              Real.exp (-(δ / 2)) * tailE + 2 / Real.sqrt x +
              Real.exp ((3 / 2 : ℝ) * δ) * leftEdgeConst δ / x ^ 2)
          = (Real.sqrt x * Real.sqrt x) * (1 - Real.exp (-δ) * (hannHat δ 1).re) +
              Real.sqrt x * Real.exp (-(δ / 2)) * hannBoxSum δ (t - δ) boxes +
              Real.sqrt x * Real.exp (-(δ / 2)) * tailE +
              Real.sqrt x * (2 / Real.sqrt x) +
              Real.sqrt x * (Real.exp ((3 / 2 : ℝ) * δ) / x ^ 2) * leftEdgeConst δ := by ring
        _ = _ := by rw [hsq_sq, h2]; ring
    rw [hmul_lhs] at hdn_mul
    linarith [hSandLo, hEFm, hdn_mul]
  · -- Upper bound: `ψ(x) - x ≤ (47/50) * √x`
    have hup_mul := mul_le_mul_of_nonneg_left hUp hsq_pos.le
    have hmul_lhs : Real.sqrt x * (Real.sqrt x * (Real.exp δ * (hannHat δ 1).re - 1) -
          Real.exp (δ / 2) * hannBoxSum δ (t + δ) boxes +
          Real.exp (δ / 2) * tailE + 2 / Real.sqrt x +
          Real.exp (-(3 / 2 : ℝ) * δ) * leftEdgeConst δ / x ^ 2) =
        x * Real.exp δ * (hannHat δ 1).re - x -
          Real.sqrt x * Real.exp (δ / 2) * hannBoxSum δ (t + δ) boxes +
          Real.sqrt x * Real.exp (δ / 2) * tailE + 2 +
          Real.sqrt x * (Real.exp (-(3 / 2 : ℝ) * δ) / x ^ 2) * leftEdgeConst δ := by
      have h2 : Real.sqrt x * (2 / Real.sqrt x) = 2 := by field_simp [hsq_pos.ne']
      calc Real.sqrt x * (Real.sqrt x * (Real.exp δ * (hannHat δ 1).re - 1) -
              Real.exp (δ / 2) * hannBoxSum δ (t + δ) boxes +
              Real.exp (δ / 2) * tailE + 2 / Real.sqrt x +
              Real.exp (-(3 / 2 : ℝ) * δ) * leftEdgeConst δ / x ^ 2)
          = (Real.sqrt x * Real.sqrt x) * (Real.exp δ * (hannHat δ 1).re - 1) -
              Real.sqrt x * Real.exp (δ / 2) * hannBoxSum δ (t + δ) boxes +
              Real.sqrt x * Real.exp (δ / 2) * tailE +
              Real.sqrt x * (2 / Real.sqrt x) +
              Real.sqrt x * (Real.exp (-(3 / 2 : ℝ) * δ) / x ^ 2) * leftEdgeConst δ := by ring
        _ = _ := by rw [hsq_sq, h2]; ring
    rw [hmul_lhs] at hup_mul
    linarith [hSandHi, hEFp, hup_mul]

/-! ### 5. Exact Abel `q / H^4` Tail Subtraction & Weighted `1 / g_j` Midpoint Master Theorem -/

/-- Any certified `ValidWideZeroList 0 H boxes` accounts for all positive `ξ`-zeros in `(0, H]`
    counted with multiplicity, so the cardinality of `I_pos` equals `∑ b.multiplicity`. -/
theorem card_pos_zerosUpTo_of_validWideZeroList {H : ℕ} {boxes : List Buthe.ZeroBox}
    (hval : ValidWideZeroList 0 H boxes) :
    ((zerosUpTo (H : ℝ)).filter (fun i => 0 < (riemannXiZeros i).im)).card =
      (boxes.map fun b => b.multiplicity).sum := by
  classical
  obtain ⟨_, hpair, hbox, hcov⟩ := hval
  have hnodup : boxes.Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    exact hpair.imp_of_mem fun {a b} ha _ hlt heq => by
      subst heq
      have := (hbox a ha).1
      linarith
  set I_pos := (zerosUpTo (H : ℝ)).filter (fun i => 0 < (riemannXiZeros i).im)
  set Z_pos : Finset ℂ := I_pos.image riemannXiZeros
  have hmem_Ipos : ∀ i, i ∈ I_pos ↔ 0 < (riemannXiZeros i).im ∧ (riemannXiZeros i).im ≤ (H : ℝ) := by
    intro i
    simp only [I_pos, Finset.mem_filter, mem_zerosUpTo]
    constructor
    · rintro ⟨hab, hpos⟩; rw [abs_of_pos hpos] at hab; exact ⟨hpos, hab⟩
    · rintro ⟨hpos, hle⟩; exact ⟨by rw [abs_of_pos hpos]; exact hle, hpos⟩
  have hmem_Zpos : ∀ z : ℂ, z ∈ Z_pos ↔ Buthe.IsZeroInBand 0 H z := by
    intro z
    simp only [Z_pos, Finset.mem_image, hmem_Ipos, Buthe.IsZeroInBand, Nat.cast_zero]
    constructor
    · rintro ⟨i, ⟨h0, hH⟩, rfl⟩
      exact ⟨riemannXiZeros_re_pos i, riemannXiZeros_re_lt_one i, h0, hH, riemannXiZeros_zeta_eq_zero i⟩
    · rintro ⟨hre0, hre1, h0, hH, hζ0⟩
      have hξ0 : riemannXi z = 0 := (riemannXi_eq_zero_iff hre0 hre1).mpr hζ0
      have hord_pos : 0 < (MeromorphicOn.divisor riemannXi ⊤ z).toNat := by
        rw [divisor_eq_analyticOrderNatAt analyticOnNhd_riemannXi]
        simp only [Int.toNat_natCast]
        have hne0 : analyticOrderAt riemannXi z ≠ 0 :=
          ((analyticOnNhd_riemannXi z (Set.mem_univ _)).analyticOrderAt_ne_zero).mpr hξ0
        have hnetop : analyticOrderAt riemannXi z ≠ ⊤ := by
          rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z
            (fun w => analyticOnNhd_riemannXi w (Set.mem_univ w))]
          intro h; have := congrFun h 0; rw [riemannXi_zero] at this; norm_num at this
        have hcast := Nat.cast_analyticOrderNatAt hnetop
        by_contra h0'; push Not at h0'
        have hz0 : analyticOrderNatAt riemannXi z = 0 := Nat.eq_zero_of_le_zero h0'
        rw [hz0, Nat.cast_zero] at hcast; exact hne0 hcast.symm
      have hsupp : z ∈ (MeromorphicOn.divisor riemannXi ⊤).support := by
        rw [Function.mem_support]; intro h0'; rw [h0'] at hord_pos; simp at hord_pos
      exact ⟨⟨⟨z, hsupp⟩, ⟨0, hord_pos⟩⟩, ⟨h0, hH⟩, rfl⟩
  have hFiber : I_pos.card = ∑ z ∈ Z_pos, (MeromorphicOn.divisor riemannXi ⊤ z).toNat := by
    have h1 : I_pos.card = ∑ _i ∈ I_pos, (1 : ℕ) := by simp
    rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := riemannXiZeros) (t := Z_pos)
      (fun i hi => Finset.mem_image_of_mem _ hi)]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [Finset.sum_const, smul_eq_mul, mul_one, ← ncard_setOf_riemannXiZeros_eq z]
    have hfin_z := finite_setOf_riemannXiZeros_eq z
    rw [Set.ncard_eq_toFinset_card _ hfin_z]
    congr 1; ext i
    simp only [Finset.mem_filter, hmem_Ipos, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    constructor
    · exact fun h => h.2
    · intro heq
      have hband := (hmem_Zpos z).mp hz
      refine ⟨?_, heq⟩
      rw [heq]; exact ⟨by simpa using hband.2.2.1, hband.2.2.2.1⟩
  let zOfBox : (b : Buthe.ZeroBox) → b ∈ boxes.toFinset → ℂ :=
    fun b hb => Classical.choose (hbox b (List.mem_toFinset.mp hb)).2.2.1
  have hzOfBox_spec : ∀ b (hb : b ∈ boxes.toFinset),
      Buthe.IsZeroInBand 0 H (zOfBox b hb) ∧ b.contains (zOfBox b hb) :=
    fun b hb => (Classical.choose_spec (hbox b (List.mem_toFinset.mp hb)).2.2.1).1
  have hzOfBox_mult : ∀ b (hb : b ∈ boxes.toFinset),
      (MeromorphicOn.divisor riemannXi ⊤ (zOfBox b hb)).toNat = b.multiplicity := by
    intro b hb
    set z := zOfBox b hb
    have ⟨hband, hcont⟩ := hzOfBox_spec b hb
    have hordζ : analyticOrderAt riemannZeta z = b.multiplicity :=
      (hbox b (List.mem_toFinset.mp hb)).2.2.2 z hband hcont
    have hAnζ : AnalyticAt ℂ riemannZeta z := by
      have hOpen : DifferentiableOn ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
        fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
      refine hOpen.analyticAt (isOpen_compl_singleton.mem_nhds ?_)
      intro h1
      have h1' : zOfBox b hb = 1 := Set.mem_singleton_iff.mp h1
      have hre1 : (zOfBox b hb).re = 1 := by rw [h1']; simp
      linarith [hband.2.1]
    have hmer : meromorphicOrderAt riemannXi z = (b.multiplicity : ℤ) := by
      rw [meromorphicOrderAt_riemannXi_eq_riemannZeta hband.1 hband.2.1,
        hAnζ.meromorphicOrderAt_eq, hordζ]
      simp
    rw [Set.top_eq_univ, MeromorphicOn.divisor_apply analyticOnNhd_riemannXi.meromorphicOn (Set.mem_univ z), hmer]
    simp
  have hBij : ∑ z ∈ Z_pos, (MeromorphicOn.divisor riemannXi ⊤ z).toNat =
      ∑ b ∈ boxes.toFinset.attach, b.1.multiplicity := by
    symm
    refine Finset.sum_bij (fun b _ => zOfBox b.1 b.2) ?_ ?_ ?_ ?_
    · intro b _
      exact (hmem_Zpos _).mpr (hzOfBox_spec b.1 b.2).1
    · intro b₁ _ b₂ _ heq
      apply Subtype.ext
      by_contra hne
      have hc1 : b₁.1.contains (zOfBox b₁.1 b₁.2) := (hzOfBox_spec b₁.1 b₁.2).2
      have hc2 : b₂.1.contains (zOfBox b₁.1 b₁.2) := heq ▸ (hzOfBox_spec b₂.1 b₂.2).2
      rcases pairwise_rel_or_symm hpair (List.mem_toFinset.mp b₁.2)
          (List.mem_toFinset.mp b₂.2) hne with h12 | h21
      · have h12r : (b₁.1.upper : ℝ) < (b₂.1.lower : ℝ) := by exact_mod_cast h12
        linarith [hc1.2, hc2.1]
      · have h21r : (b₂.1.upper : ℝ) < (b₁.1.lower : ℝ) := by exact_mod_cast h21
        linarith [hc2.2, hc1.1]
    · intro z hz
      have hband : Buthe.IsZeroInBand 0 H z := (hmem_Zpos z).mp hz
      obtain ⟨b, hb_mem, hb_cont⟩ := hcov z hband
      have hb_fin : b ∈ boxes.toFinset := List.mem_toFinset.mpr hb_mem
      refine ⟨⟨b, hb_fin⟩, Finset.mem_attach _ _, ?_⟩
      exact ((Classical.choose_spec (hbox b hb_mem).2.2.1).2 z ⟨hband, hb_cont⟩).symm
    · intro b _
      rw [hzOfBox_mult b.1 b.2]
  rw [hFiber, hBij, Finset.sum_attach (s := boxes.toFinset) (f := fun b => b.multiplicity),
    ← List.sum_toFinset _ hnodup]

/-- Tighter Full-RH tail bound automatically subtracting `q / H ^ 4` where
    `q = (boxes.map fun b => b.multiplicity).sum`, requiring zero extra hypotheses beyond
    `ValidWideZeroList 0 H boxes` (`3.04×` tighter at `H = 3.15 × 10^{10}`). -/
theorem norm_hann_zero_tail_le_of_validWideZeroList {δ t : ℝ} (hδ : 0 < δ)
    {H : ℕ} (hH : 530 ≤ (H : ℝ)) (hκ : Real.pi ^ 2 + δ ^ 2 / 4 < (δ * (H : ℝ)) ^ 2)
    {boxes : List Buthe.ZeroBox} (hval : ValidWideZeroList 0 H boxes) :
    ‖∑' i : {i : RiemannXiZerosIndex // i ∉ zerosUpTo (H : ℝ)},
        hannZeroTerm δ t (riemannXiZeros i.1)‖ ≤
      Real.exp (t / 2) * hannTailConstSub δ H (boxes.map fun b => (b.multiplicity : ℝ)).sum := by
  classical
  set I_pos := (zerosUpTo (H : ℝ)).filter (fun i => 0 < (riemannXiZeros i).im)
  have hI_pos : ∀ i ∈ I_pos, 0 < (riemannXiZeros i).im ∧ (riemannXiZeros i).im ≤ (H : ℝ) := by
    intro i hi
    have ⟨hmem, hpos⟩ := Finset.mem_filter.mp hi
    have hab := (mem_zerosUpTo i).mp hmem
    rw [abs_of_pos hpos] at hab
    exact ⟨hpos, hab⟩
  have hsub := norm_hann_zero_tail_le_sub (t := t) hδ hH hκ I_pos hI_pos
  have hcard : (I_pos.card : ℝ) = (boxes.map fun b => (b.multiplicity : ℝ)).sum := by
    rw [card_pos_zerosUpTo_of_validWideZeroList hval]
    simp [Function.comp_def]
  rwa [hcard] at hsub

/-- Specialization of `norm_hann_zero_tail_le_of_validWideZeroList` to `Buthe.ValidZeroList`. -/
theorem norm_hann_zero_tail_le_of_validZeroList {δ t : ℝ} (hδ : 0 < δ)
    {H : ℕ} (hH : 530 ≤ (H : ℝ)) (hκ : Real.pi ^ 2 + δ ^ 2 / 4 < (δ * (H : ℝ)) ^ 2)
    {boxes : List Buthe.ZeroBox} (hval : Buthe.ValidZeroList 0 H boxes) :
    ‖∑' i : {i : RiemannXiZerosIndex // i ∉ zerosUpTo (H : ℝ)},
        hannZeroTerm δ t (riemannXiZeros i.1)‖ ≤
      Real.exp (t / 2) * hannTailConstSub δ H (boxes.map fun b => (b.multiplicity : ℝ)).sum :=
  norm_hann_zero_tail_le_of_validWideZeroList hδ hH hκ (ValidWideZeroList.of_validZeroList hval)

/-- Weighted midpoint substitution error bound for arbitrary-width boxes (`ValidWideZeroList`),
    bounding each box `b` by `m_b * r_b * ((Tmax + δ) / g_b + 1 / g_b^2)`. -/
theorem hann_finite_sum_sub_boxes_weighted_le {δ : ℝ} (hδ : 0 < δ) {t Tmax : ℝ} (ht : |t| ≤ Tmax)
    {H : ℕ} {boxes : List Buthe.ZeroBox} (hval : ValidWideZeroList 0 H boxes) :
    |(∑ i ∈ zerosUpTo (H : ℝ), hannZeroTerm δ t (riemannXiZeros i)).re -
      Real.exp (t / 2) * hannBoxSum δ t boxes| ≤
      Real.exp (t / 2) * hannMidErrConstWeighted δ boxes Tmax := by
  classical
  obtain ⟨hcrit, hpair, hbox, hcov⟩ := hval
  have hnodup : boxes.Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    exact hpair.imp_of_mem fun {a b} ha _ hlt heq => by
      subst heq
      have := (hbox a ha).1
      linarith
  set I_pos := (zerosUpTo (H : ℝ)).filter (fun i => 0 < (riemannXiZeros i).im)
  set I_neg := (zerosUpTo (H : ℝ)).filter (fun i => (riemannXiZeros i).im < 0)
  have hdisj : Disjoint I_pos I_neg := by
    rw [Finset.disjoint_left]; intro i h1 h2
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hun : zerosUpTo (H : ℝ) = I_pos ∪ I_neg := by
    ext i
    simp only [I_pos, I_neg, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hi
      rcases lt_or_gt_of_ne (riemannXiZeros_im_ne_zero i) with hlt | hgt
      · exact Or.inr ⟨hi, hlt⟩
      · exact Or.inl ⟨hi, hgt⟩
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
  obtain ⟨e, he⟩ := exists_equiv_riemannXiZeros_conj
  have hI_neg_eq : I_neg = I_pos.image e := by
    ext j
    simp only [I_pos, I_neg, Finset.mem_image, Finset.mem_filter, mem_zerosUpTo]
    constructor
    · rintro ⟨hab, hneg⟩
      refine ⟨e.symm j, ⟨?_, ?_⟩, e.apply_symm_apply j⟩
      · have heq := he (e.symm j)
        rw [e.apply_symm_apply] at heq
        have him : (riemannXiZeros (e.symm j)).im = -(riemannXiZeros j).im := by
          have := congrArg Complex.im heq; simp at this; linarith
        rw [him, abs_neg]; exact hab
      · have heq := he (e.symm j)
        rw [e.apply_symm_apply] at heq
        have him : (riemannXiZeros (e.symm j)).im = -(riemannXiZeros j).im := by
          have := congrArg Complex.im heq; simp at this; linarith
        linarith
    · rintro ⟨i, ⟨hab, hpos⟩, rfl⟩
      rw [he i, Complex.conj_im, abs_neg]
      exact ⟨hab, by linarith⟩
  have hRe_eq : (∑ i ∈ zerosUpTo (H : ℝ), hannZeroTerm δ t (riemannXiZeros i)).re =
      2 * ∑ i ∈ I_pos, (hannZeroTerm δ t (riemannXiZeros i)).re := by
    rw [hun, Finset.sum_union hdisj, Complex.add_re, hI_neg_eq,
      Finset.sum_image (fun _ _ _ _ h => e.injective h), Complex.re_sum, Complex.re_sum]
    have hconj : ∑ i ∈ I_pos, (hannZeroTerm δ t (riemannXiZeros (e i))).re =
        ∑ i ∈ I_pos, (hannZeroTerm δ t (riemannXiZeros i)).re := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [he i, hannZeroTerm_conj, Complex.conj_re]
    rw [hconj]; ring
  set Z_pos : Finset ℂ := I_pos.image riemannXiZeros
  have hmem_Ipos : ∀ i, i ∈ I_pos ↔ 0 < (riemannXiZeros i).im ∧ (riemannXiZeros i).im ≤ (H : ℝ) := by
    intro i
    simp only [I_pos, Finset.mem_filter, mem_zerosUpTo]
    constructor
    · rintro ⟨hab, hpos⟩; rw [abs_of_pos hpos] at hab; exact ⟨hpos, hab⟩
    · rintro ⟨hpos, hle⟩; exact ⟨by rw [abs_of_pos hpos]; exact hle, hpos⟩
  have hmem_Zpos : ∀ z : ℂ, z ∈ Z_pos ↔ Buthe.IsZeroInBand 0 H z := by
    intro z
    simp only [Z_pos, Finset.mem_image, hmem_Ipos, Buthe.IsZeroInBand, Nat.cast_zero]
    constructor
    · rintro ⟨i, ⟨h0, hH⟩, rfl⟩
      exact ⟨riemannXiZeros_re_pos i, riemannXiZeros_re_lt_one i, h0, hH, riemannXiZeros_zeta_eq_zero i⟩
    · rintro ⟨hre0, hre1, h0, hH, hζ0⟩
      have hξ0 : riemannXi z = 0 := (riemannXi_eq_zero_iff hre0 hre1).mpr hζ0
      have hord_pos : 0 < (MeromorphicOn.divisor riemannXi ⊤ z).toNat := by
        rw [divisor_eq_analyticOrderNatAt analyticOnNhd_riemannXi]
        simp only [Int.toNat_natCast]
        have hne0 : analyticOrderAt riemannXi z ≠ 0 :=
          ((analyticOnNhd_riemannXi z (Set.mem_univ _)).analyticOrderAt_ne_zero).mpr hξ0
        have hnetop : analyticOrderAt riemannXi z ≠ ⊤ := by
          rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z
            (fun w => analyticOnNhd_riemannXi w (Set.mem_univ w))]
          intro h; have := congrFun h 0; rw [riemannXi_zero] at this; norm_num at this
        have hcast := Nat.cast_analyticOrderNatAt hnetop
        by_contra h0'; push Not at h0'
        have hz0 : analyticOrderNatAt riemannXi z = 0 := Nat.eq_zero_of_le_zero h0'
        rw [hz0, Nat.cast_zero] at hcast; exact hne0 hcast.symm
      have hsupp : z ∈ (MeromorphicOn.divisor riemannXi ⊤).support := by
        rw [Function.mem_support]; intro h0'; rw [h0'] at hord_pos; simp at hord_pos
      exact ⟨⟨⟨z, hsupp⟩, ⟨0, hord_pos⟩⟩, ⟨h0, hH⟩, rfl⟩
  have hFiber : ∑ i ∈ I_pos, (hannZeroTerm δ t (riemannXiZeros i)).re =
      ∑ z ∈ Z_pos, ((MeromorphicOn.divisor riemannXi ⊤ z).toNat : ℝ) * (hannZeroTerm δ t z).re := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := riemannXiZeros) (t := Z_pos)
      (fun i hi => Finset.mem_image_of_mem _ hi)]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hcongr : ∑ i ∈ I_pos.filter (fun i => riemannXiZeros i = z),
          (hannZeroTerm δ t (riemannXiZeros i)).re =
        ((I_pos.filter (fun i => riemannXiZeros i = z)).card : ℝ) * (hannZeroTerm δ t z).re := by
      have h1 : ∑ i ∈ I_pos.filter (fun i => riemannXiZeros i = z),
            (hannZeroTerm δ t (riemannXiZeros i)).re =
          ∑ _i ∈ I_pos.filter (fun i => riemannXiZeros i = z), (hannZeroTerm δ t z).re :=
        Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      rw [h1, Finset.sum_const, nsmul_eq_mul]
    rw [hcongr]
    congr 1
    have hcard_z : (I_pos.filter (fun i => riemannXiZeros i = z)).card =
        (MeromorphicOn.divisor riemannXi ⊤ z).toNat := by
      rw [← ncard_setOf_riemannXiZeros_eq z]
      have hfin_z := finite_setOf_riemannXiZeros_eq z
      rw [Set.ncard_eq_toFinset_card _ hfin_z]
      congr 1; ext i
      simp only [Finset.mem_filter, hmem_Ipos, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      constructor
      · exact fun h => h.2
      · intro heq
        have hband := (hmem_Zpos z).mp hz
        refine ⟨?_, heq⟩
        rw [heq]; exact ⟨by simpa using hband.2.2.1, hband.2.2.2.1⟩
    exact_mod_cast hcard_z
  let zOfBox : (b : Buthe.ZeroBox) → b ∈ boxes.toFinset → ℂ :=
    fun b hb => Classical.choose (hbox b (List.mem_toFinset.mp hb)).2.2.1
  have hzOfBox_spec : ∀ b (hb : b ∈ boxes.toFinset),
      Buthe.IsZeroInBand 0 H (zOfBox b hb) ∧ b.contains (zOfBox b hb) :=
    fun b hb => (Classical.choose_spec (hbox b (List.mem_toFinset.mp hb)).2.2.1).1
  have hzOfBox_mult : ∀ b (hb : b ∈ boxes.toFinset),
      (MeromorphicOn.divisor riemannXi ⊤ (zOfBox b hb)).toNat = b.multiplicity := by
    intro b hb
    set z := zOfBox b hb
    have ⟨hband, hcont⟩ := hzOfBox_spec b hb
    have hordζ : analyticOrderAt riemannZeta z = b.multiplicity :=
      (hbox b (List.mem_toFinset.mp hb)).2.2.2 z hband hcont
    have hAnζ : AnalyticAt ℂ riemannZeta z := by
      have hOpen : DifferentiableOn ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
        fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
      refine hOpen.analyticAt (isOpen_compl_singleton.mem_nhds ?_)
      intro h1
      have h1' : zOfBox b hb = 1 := Set.mem_singleton_iff.mp h1
      have hre1 : (zOfBox b hb).re = 1 := by rw [h1']; simp
      linarith [hband.2.1]
    have hmer : meromorphicOrderAt riemannXi z = (b.multiplicity : ℤ) := by
      rw [meromorphicOrderAt_riemannXi_eq_riemannZeta hband.1 hband.2.1,
        hAnζ.meromorphicOrderAt_eq, hordζ]
      simp
    rw [Set.top_eq_univ, MeromorphicOn.divisor_apply analyticOnNhd_riemannXi.meromorphicOn (Set.mem_univ z), hmer]
    simp
  have hBij : ∑ z ∈ Z_pos, ((MeromorphicOn.divisor riemannXi ⊤ z).toNat : ℝ) * (hannZeroTerm δ t z).re =
      ∑ b ∈ boxes.toFinset.attach,
        (b.1.multiplicity : ℝ) * (hannZeroTerm δ t (zOfBox b.1 b.2)).re := by
    symm
    refine Finset.sum_bij (fun b _ => zOfBox b.1 b.2) ?_ ?_ ?_ ?_
    · intro b _
      exact (hmem_Zpos _).mpr (hzOfBox_spec b.1 b.2).1
    · intro b₁ _ b₂ _ heq
      apply Subtype.ext
      by_contra hne
      have hc1 : b₁.1.contains (zOfBox b₁.1 b₁.2) := (hzOfBox_spec b₁.1 b₁.2).2
      have hc2 : b₂.1.contains (zOfBox b₁.1 b₁.2) := heq ▸ (hzOfBox_spec b₂.1 b₂.2).2
      rcases pairwise_rel_or_symm hpair (List.mem_toFinset.mp b₁.2)
          (List.mem_toFinset.mp b₂.2) hne with h12 | h21
      · have h12r : (b₁.1.upper : ℝ) < (b₂.1.lower : ℝ) := by exact_mod_cast h12
        linarith [hc1.2, hc2.1]
      · have h21r : (b₂.1.upper : ℝ) < (b₁.1.lower : ℝ) := by exact_mod_cast h21
        linarith [hc2.2, hc1.1]
    · intro z hz
      have hband : Buthe.IsZeroInBand 0 H z := (hmem_Zpos z).mp hz
      obtain ⟨b, hb_mem, hb_cont⟩ := hcov z hband
      have hb_fin : b ∈ boxes.toFinset := List.mem_toFinset.mpr hb_mem
      refine ⟨⟨b, hb_fin⟩, Finset.mem_attach _ _, ?_⟩
      exact ((Classical.choose_spec (hbox b hb_mem).2.2.1).2 z ⟨hband, hb_cont⟩).symm
    · intro b _
      rw [hzOfBox_mult b.1 b.2]
  have hBoxSum_eq : Real.exp (t / 2) * hannBoxSum δ t boxes =
      2 * ∑ b ∈ boxes.toFinset.attach,
        (b.1.multiplicity : ℝ) * (hannZeroTerm δ t ((1 / 2 : ℂ) + (boxMid b.1 : ℂ) * I)).re := by
    unfold hannBoxSum
    have h1 : (boxes.map fun b => (b.multiplicity : ℝ) * hannBoxTerm δ t (boxMid b)).sum =
        ∑ b ∈ boxes.toFinset, (b.multiplicity : ℝ) * hannBoxTerm δ t (boxMid b) :=
      (List.sum_toFinset _ hnodup).symm
    rw [h1, ← Finset.sum_attach (s := boxes.toFinset)]
    have hmul : Real.exp (t / 2) * (2 * ∑ x ∈ boxes.toFinset.attach,
          (x.1.multiplicity : ℝ) * hannBoxTerm δ t (boxMid x.1)) =
        2 * ∑ x ∈ boxes.toFinset.attach,
          (x.1.multiplicity : ℝ) * (Real.exp (t / 2) * hannBoxTerm δ t (boxMid x.1)) := by
      rw [← mul_assoc, mul_comm (Real.exp (t / 2)) 2, mul_assoc, Finset.mul_sum]
      exact congrArg (2 * ·) (Finset.sum_congr rfl fun x _ => by ring)
    rw [hmul]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hannZeroTerm_re_half]
  rw [hRe_eq, hFiber, hBij, hBoxSum_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)).trans ?_
  have hterm_le : ∀ x ∈ boxes.toFinset.attach,
      |(x.1.multiplicity : ℝ) * (hannZeroTerm δ t (zOfBox x.1 x.2)).re -
        (x.1.multiplicity : ℝ) * (hannZeroTerm δ t ((1 / 2 : ℂ) + (boxMid x.1 : ℂ) * I)).re| ≤
      (Real.exp (t / 2) * Real.exp (δ / 2)) *
        ((x.1.multiplicity : ℝ) * boxHalfWidth x.1 *
          ((Tmax + δ) / boxLowerNorm x.1 + 1 / boxLowerNorm x.1 ^ 2)) := by
    intro x _
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    set z := zOfBox x.1 x.2
    have ⟨hband, hcont⟩ := hzOfBox_spec x.1 x.2
    have hle_lu : (x.1.lower : ℝ) ≤ (x.1.upper : ℝ) := by
      exact_mod_cast (hbox x.1 (List.mem_toFinset.mp x.2)).1
    have hmid_eq : boxMid x.1 = ((x.1.lower : ℝ) + (x.1.upper : ℝ)) / 2 := by
      unfold boxMid; push_cast; ring
    have hmid_ge : (x.1.lower : ℝ) ≤ boxMid x.1 := by linarith
    have hz_re : z.re = 1 / 2 := hcrit z hband
    have hz_eq : z = (1 / 2 : ℂ) + (z.im : ℂ) * I := by
      apply Complex.ext <;> simp [hz_re]
    set g : ℝ := boxLowerNorm x.1
    have hg_pos : 0 < g := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hnorm_ge : ∀ y : ℝ, (x.1.lower : ℝ) ≤ y → g ≤ ‖(1 / 2 : ℂ) + (y : ℂ) * I‖ := by
      intro y hy
      dsimp only [g, boxLowerNorm]
      refine max_le ?_ ?_
      · have h := Complex.abs_re_le_norm ((1 / 2 : ℂ) + (y : ℂ) * I)
        have hre : ((1 / 2 : ℂ) + (y : ℂ) * I).re = 1 / 2 := by simp
        rw [hre, abs_of_pos (by norm_num)] at h; exact h
      · have h := Complex.abs_im_le_norm ((1 / 2 : ℂ) + (y : ℂ) * I)
        have him : ((1 / 2 : ℂ) + (y : ℂ) * I).im = y := by simp
        rw [him] at h
        exact hy.trans ((le_abs_self y).trans h)
    have hdist : |z.im - boxMid x.1| ≤ boxHalfWidth x.1 := by
      unfold boxHalfWidth
      rw [hmid_eq, abs_le]
      constructor <;> linarith [hcont.1, hcont.2]
    have hTmax_nn : 0 ≤ Tmax := le_trans (abs_nonneg t) ht
    have hLip : (|t| + δ) / g + 1 / g ^ 2 ≤ (Tmax + δ) / g + 1 / g ^ 2 :=
      add_le_add (div_le_div_of_nonneg_right (by linarith) hg_pos.le) le_rfl
    have hdiff_le : |(hannZeroTerm δ t z).re -
          (hannZeroTerm δ t ((1 / 2 : ℂ) + (boxMid x.1 : ℂ) * I)).re| ≤
        Real.exp (t / 2) * Real.exp (δ / 2) *
          ((Tmax + δ) / g + 1 / g ^ 2) * boxHalfWidth x.1 := by
      rw [hz_eq, ← Complex.sub_re]
      refine (Complex.abs_re_le_norm _).trans
        ((norm_hannZeroTerm_sub_le_of_lower hδ t g z.im (boxMid x.1) hg_pos
          (hnorm_ge z.im hcont.1) (hnorm_ge (boxMid x.1) hmid_ge)).trans ?_)
      have h1 := mul_le_mul_of_nonneg_left hLip
        (by positivity : 0 ≤ Real.exp (t / 2) * Real.exp (δ / 2))
      exact mul_le_mul h1 hdist (abs_nonneg _) (by positivity)
    calc (x.1.multiplicity : ℝ) *
          |(hannZeroTerm δ t z).re -
            (hannZeroTerm δ t ((1 / 2 : ℂ) + (boxMid x.1 : ℂ) * I)).re|
        ≤ (x.1.multiplicity : ℝ) *
            (Real.exp (t / 2) * Real.exp (δ / 2) *
              ((Tmax + δ) / g + 1 / g ^ 2) * boxHalfWidth x.1) :=
          mul_le_mul_of_nonneg_left hdiff_le (Nat.cast_nonneg _)
      _ = (Real.exp (t / 2) * Real.exp (δ / 2)) *
            ((x.1.multiplicity : ℝ) * boxHalfWidth x.1 *
              ((Tmax + δ) / g + 1 / g ^ 2)) := by ring
  have hWeightedSum :
      (boxes.map fun b =>
        (b.multiplicity : ℝ) * boxHalfWidth b *
          ((Tmax + δ) / boxLowerNorm b + 1 / boxLowerNorm b ^ 2)).sum =
      ∑ x ∈ boxes.toFinset.attach,
        (x.1.multiplicity : ℝ) * boxHalfWidth x.1 *
          ((Tmax + δ) / boxLowerNorm x.1 + 1 / boxLowerNorm x.1 ^ 2) := by
    rw [← List.sum_toFinset _ hnodup, ← Finset.sum_attach]
  calc 2 * ∑ x ∈ boxes.toFinset.attach,
        |(x.1.multiplicity : ℝ) * (hannZeroTerm δ t (zOfBox x.1 x.2)).re -
          (x.1.multiplicity : ℝ) * (hannZeroTerm δ t ((1 / 2 : ℂ) + (boxMid x.1 : ℂ) * I)).re|
      ≤ 2 * ∑ x ∈ boxes.toFinset.attach,
          (Real.exp (t / 2) * Real.exp (δ / 2)) *
            ((x.1.multiplicity : ℝ) * boxHalfWidth x.1 *
              ((Tmax + δ) / boxLowerNorm x.1 + 1 / boxLowerNorm x.1 ^ 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by norm_num)
    _ = Real.exp (t / 2) * hannMidErrConstWeighted δ boxes Tmax := by
        rw [← Finset.mul_sum, ← hWeightedSum]
        unfold hannMidErrConstWeighted; ring

/-- **Tight Master Stage-3 Full-RH Theorem (Wide Boxes + Exact Abel `q / H^4` Subtraction)**:
    Combines OpenAI Family 384 (via `Stage3ContourBounds`) with ANY wide-box isolation list
    `ValidWideZeroList 0 H boxes` (`H ≥ 530`), replacing `hannTailConst` by the `3.04×` tighter
    `hannTailConstSub δ H (∑ m_j)` and `hannMidErrConst` by the per-box `1 / g_j`-weighted
    `hannMidErrConstWeighted δ boxes Tmax`. -/
theorem psiBoundOn_of_validWideZeroList_OAI_RH_tight
    {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 10)
    {H : ℕ} (hH : 530 ≤ (H : ℝ)) (hκ : Real.pi ^ 2 + δ ^ 2 / 4 < (δ * (H : ℝ)) ^ 2)
    {boxes : List Buthe.ZeroBox} (hval : ValidWideZeroList 0 H boxes)
    {lo hi : ℕ} (hlo : 1 ≤ lo)
    (hBound : ∀ x : ℝ, (lo : ℝ) < x → x ≤ (hi : ℝ) →
      let t := Real.log x
      let Tmax := max |Real.log (lo : ℝ) - δ| |Real.log (hi : ℝ) + δ|
      let q : ℝ := (boxes.map fun b => (b.multiplicity : ℝ)).sum
      let tailE := hannTailConstSub δ H q + hannMidErrConstWeighted δ boxes Tmax
      Real.sqrt x * (Real.exp δ * (hannHat δ 1).re - 1) -
          Real.exp (δ / 2) * hannBoxSum δ (t + δ) boxes +
          Real.exp (δ / 2) * tailE + 2 / Real.sqrt x +
          Real.exp (-(3 / 2 : ℝ) * δ) * leftEdgeConst δ / x ^ 2 ≤ 47 / 50 ∧
      Real.sqrt x * (1 - Real.exp (-δ) * (hannHat δ 1).re) +
          Real.exp (-(δ / 2)) * hannBoxSum δ (t - δ) boxes +
          Real.exp (-(δ / 2)) * tailE + 2 / Real.sqrt x +
          Real.exp ((3 / 2 : ℝ) * δ) * leftEdgeConst δ / x ^ 2 ≤ 47 / 50) :
    Buthe.PsiBoundOn lo hi := by
  intro x hlo_x hx_hi
  have hlo1 : (1 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  set t : ℝ := Real.log x
  set Tmax : ℝ := max |Real.log (lo : ℝ) - δ| |Real.log (hi : ℝ) + δ|
  set q : ℝ := (boxes.map fun b => (b.multiplicity : ℝ)).sum
  set tailE : ℝ := hannTailConstSub δ H q + hannMidErrConstWeighted δ boxes Tmax
  have hEF_real : ∀ u : ℝ, |u| ≤ Tmax →
      |psiSmooth δ u - Real.exp u * (hannHat δ 1).re + Real.exp (u / 2) * hannBoxSum δ u boxes| ≤
        2 + Real.exp (-(3 / 2 : ℝ) * u) * leftEdgeConst δ + Real.exp (u / 2) * tailE := by
    intro u hu
    have hMain := explicit_formula_hann_OAI_RH hδ hδ_le u
    have hSplit := (summable_hannZeroTerm hδ u).sum_add_tsum_subtype_compl (zerosUpTo (H : ℝ))
    have hTail := norm_hann_zero_tail_le_of_validWideZeroList (t := u) hδ hH hκ hval
    have hMid := hann_finite_sum_sub_boxes_weighted_le hδ hu hval
    have hRe_main : |psiSmooth δ u - Real.exp u * (hannHat δ 1).re +
          (∑' i : RiemannXiZerosIndex, hannZeroTerm δ u (riemannXiZeros i)).re| ≤
        2 + Real.exp (-(3 / 2 : ℝ) * u) * leftEdgeConst δ := by
      refine le_trans ?_ hMain
      have hre : ((psiSmooth δ u : ℂ) - Complex.exp (u : ℂ) * hannHat δ 1 +
            ∑' i : RiemannXiZerosIndex, hannZeroTerm δ u (riemannXiZeros i)).re =
          psiSmooth δ u - Real.exp u * (hannHat δ 1).re +
            (∑' i : RiemannXiZerosIndex, hannZeroTerm δ u (riemannXiZeros i)).re := by
        rw [← Complex.ofReal_exp]
        simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      rw [← hre]; exact Complex.abs_re_le_norm _
    have hRe_split : (∑' i : RiemannXiZerosIndex, hannZeroTerm δ u (riemannXiZeros i)).re =
        (∑ i ∈ zerosUpTo (H : ℝ), hannZeroTerm δ u (riemannXiZeros i)).re +
          (∑' i : {i : RiemannXiZerosIndex // i ∉ zerosUpTo (H : ℝ)},
            hannZeroTerm δ u (riemannXiZeros i.1)).re := by
      rw [← hSplit, Complex.add_re]
    have hRe_tail : |(∑' i : {i : RiemannXiZerosIndex // i ∉ zerosUpTo (H : ℝ)},
          hannZeroTerm δ u (riemannXiZeros i.1)).re| ≤ Real.exp (u / 2) * hannTailConstSub δ H q :=
      (Complex.abs_re_le_norm _).trans hTail
    have hRea : psiSmooth δ u - Real.exp u * (hannHat δ 1).re + Real.exp (u / 2) * hannBoxSum δ u boxes =
        (psiSmooth δ u - Real.exp u * (hannHat δ 1).re +
          (∑' i : RiemannXiZerosIndex, hannZeroTerm δ u (riemannXiZeros i)).re) -
        ((∑ i ∈ zerosUpTo (H : ℝ), hannZeroTerm δ u (riemannXiZeros i)).re -
          Real.exp (u / 2) * hannBoxSum δ u boxes) -
        (∑' i : {i : RiemannXiZerosIndex // i ∉ zerosUpTo (H : ℝ)},
          hannZeroTerm δ u (riemannXiZeros i.1)).re := by
      rw [hRe_split]; ring
    rw [hRea]
    have htri := abs_sub_le
      ((psiSmooth δ u - Real.exp u * (hannHat δ 1).re +
          (∑' i : RiemannXiZerosIndex, hannZeroTerm δ u (riemannXiZeros i)).re) -
        ((∑ i ∈ zerosUpTo (H : ℝ), hannZeroTerm δ u (riemannXiZeros i)).re -
          Real.exp (u / 2) * hannBoxSum δ u boxes))
      0
      (∑' i : {i : RiemannXiZerosIndex // i ∉ zerosUpTo (H : ℝ)},
          hannZeroTerm δ u (riemannXiZeros i.1)).re
    have htri2 := abs_sub_le
      (psiSmooth δ u - Real.exp u * (hannHat δ 1).re +
          (∑' i : RiemannXiZerosIndex, hannZeroTerm δ u (riemannXiZeros i)).re)
      0
      ((∑ i ∈ zerosUpTo (H : ℝ), hannZeroTerm δ u (riemannXiZeros i)).re -
          Real.exp (u / 2) * hannBoxSum δ u boxes)
    simp only [sub_zero, zero_sub, abs_neg] at htri htri2
    have htailE_eq : Real.exp (u / 2) * tailE =
        Real.exp (u / 2) * hannTailConstSub δ H q +
          Real.exp (u / 2) * hannMidErrConstWeighted δ boxes Tmax := by
      dsimp only [tailE]; ring
    linarith
  have ht_lo : Real.log (lo : ℝ) ≤ t := Real.log_le_log (by linarith) hlo_x.le
  have ht_hi : t ≤ Real.log (hi : ℝ) := Real.log_le_log hx_pos hx_hi
  have htp_le : |t + δ| ≤ Tmax := by
    rw [abs_le]
    have h1 : Real.log (lo : ℝ) - δ ≤ t + δ := by linarith
    have h2 : t + δ ≤ Real.log (hi : ℝ) + δ := by linarith
    constructor
    · linarith [neg_abs_le (Real.log (lo : ℝ) - δ), le_max_left |Real.log (lo : ℝ) - δ| |Real.log (hi : ℝ) + δ|]
    · linarith [le_abs_self (Real.log (hi : ℝ) + δ), le_max_right |Real.log (lo : ℝ) - δ| |Real.log (hi : ℝ) + δ|]
  have htm_le : |t - δ| ≤ Tmax := by
    rw [abs_le]
    have h1 : Real.log (lo : ℝ) - δ ≤ t - δ := by linarith
    have h2 : t - δ ≤ Real.log (hi : ℝ) + δ := by linarith
    constructor
    · linarith [neg_abs_le (Real.log (lo : ℝ) - δ), le_max_left |Real.log (lo : ℝ) - δ| |Real.log (hi : ℝ) + δ|]
    · linarith [le_abs_self (Real.log (hi : ℝ) + δ), le_max_right |Real.log (lo : ℝ) - δ| |Real.log (hi : ℝ) + δ|]
  have hexp_t : Real.exp t = x := Real.exp_log hx_pos
  have hexp_half : Real.exp (t / 2) = Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos]; congr 1; dsimp only [t]; ring
  have hexp_tp : Real.exp (t + δ) = x * Real.exp δ := by rw [Real.exp_add, hexp_t]
  have hexp_tm : Real.exp (t - δ) = x * Real.exp (-δ) := by rw [sub_eq_add_neg, Real.exp_add, hexp_t]
  have hexp_tp2 : Real.exp ((t + δ) / 2) = Real.sqrt x * Real.exp (δ / 2) := by
    rw [add_div, Real.exp_add, hexp_half]
  have hexp_tm2 : Real.exp ((t - δ) / 2) = Real.sqrt x * Real.exp (-(δ / 2)) := by
    rw [sub_div, sub_eq_add_neg, Real.exp_add, hexp_half]
  have hexp_32 : Real.exp (-(3 / 2 : ℝ) * t) = Real.sqrt x / x ^ 2 := by
    have hmul : Real.exp (-(3 / 2 : ℝ) * t) * x ^ 2 = Real.sqrt x := by
      have hx2 : x ^ 2 = Real.exp (2 * t) := by
        rw [show (2 : ℝ) * t = t + t by ring, Real.exp_add, hexp_t]; ring
      rw [hx2, ← Real.exp_add, show -(3 / 2 : ℝ) * t + 2 * t = t / 2 by ring, hexp_half]
    rw [eq_div_iff (pow_ne_zero 2 hx_pos.ne')]
    exact hmul
  have hexp_32p : Real.exp (-(3 / 2 : ℝ) * (t + δ)) =
      Real.sqrt x * (Real.exp (-(3 / 2 : ℝ) * δ) / x ^ 2) := by
    rw [mul_add, Real.exp_add, hexp_32]; ring
  have hexp_32m : Real.exp (-(3 / 2 : ℝ) * (t - δ)) =
      Real.sqrt x * (Real.exp ((3 / 2 : ℝ) * δ) / x ^ 2) := by
    rw [show -(3 / 2 : ℝ) * (t - δ) = -(3 / 2 : ℝ) * t + (3 / 2 : ℝ) * δ by ring,
      Real.exp_add, hexp_32]; ring
  obtain ⟨hSandLo, hSandHi⟩ := psiSmooth_sandwich hδ hx1
  obtain ⟨hUp, hDn⟩ := hBound x hlo_x hx_hi
  have hEFp := (abs_le.mp (hEF_real (t + δ) htp_le)).2
  have hEFm := (abs_le.mp (hEF_real (t - δ) htm_le)).1
  rw [hexp_tp, hexp_tp2, hexp_32p] at hEFp
  rw [hexp_tm, hexp_tm2, hexp_32m] at hEFm
  have hsq_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
  rw [abs_le]
  constructor
  · have hdn_mul := mul_le_mul_of_nonneg_left hDn hsq_pos.le
    have hmul_lhs : Real.sqrt x * (Real.sqrt x * (1 - Real.exp (-δ) * (hannHat δ 1).re) +
          Real.exp (-(δ / 2)) * hannBoxSum δ (t - δ) boxes +
          Real.exp (-(δ / 2)) * tailE + 2 / Real.sqrt x +
          Real.exp ((3 / 2 : ℝ) * δ) * leftEdgeConst δ / x ^ 2) =
        x - x * Real.exp (-δ) * (hannHat δ 1).re +
          Real.sqrt x * Real.exp (-(δ / 2)) * hannBoxSum δ (t - δ) boxes +
          Real.sqrt x * Real.exp (-(δ / 2)) * tailE + 2 +
          Real.sqrt x * (Real.exp ((3 / 2 : ℝ) * δ) / x ^ 2) * leftEdgeConst δ := by
      have h2 : Real.sqrt x * (2 / Real.sqrt x) = 2 := by field_simp [hsq_pos.ne']
      calc Real.sqrt x * (Real.sqrt x * (1 - Real.exp (-δ) * (hannHat δ 1).re) +
              Real.exp (-(δ / 2)) * hannBoxSum δ (t - δ) boxes +
              Real.exp (-(δ / 2)) * tailE + 2 / Real.sqrt x +
              Real.exp ((3 / 2 : ℝ) * δ) * leftEdgeConst δ / x ^ 2)
          = (Real.sqrt x * Real.sqrt x) * (1 - Real.exp (-δ) * (hannHat δ 1).re) +
              Real.sqrt x * Real.exp (-(δ / 2)) * hannBoxSum δ (t - δ) boxes +
              Real.sqrt x * Real.exp (-(δ / 2)) * tailE +
              Real.sqrt x * (2 / Real.sqrt x) +
              Real.sqrt x * (Real.exp ((3 / 2 : ℝ) * δ) / x ^ 2) * leftEdgeConst δ := by ring
        _ = _ := by rw [hsq_sq, h2]; ring
    rw [hmul_lhs] at hdn_mul
    linarith [hSandLo, hEFm, hdn_mul]
  · have hup_mul := mul_le_mul_of_nonneg_left hUp hsq_pos.le
    have hmul_lhs : Real.sqrt x * (Real.sqrt x * (Real.exp δ * (hannHat δ 1).re - 1) -
          Real.exp (δ / 2) * hannBoxSum δ (t + δ) boxes +
          Real.exp (δ / 2) * tailE + 2 / Real.sqrt x +
          Real.exp (-(3 / 2 : ℝ) * δ) * leftEdgeConst δ / x ^ 2) =
        x * Real.exp δ * (hannHat δ 1).re - x -
          Real.sqrt x * Real.exp (δ / 2) * hannBoxSum δ (t + δ) boxes +
          Real.sqrt x * Real.exp (δ / 2) * tailE + 2 +
          Real.sqrt x * (Real.exp (-(3 / 2 : ℝ) * δ) / x ^ 2) * leftEdgeConst δ := by
      have h2 : Real.sqrt x * (2 / Real.sqrt x) = 2 := by field_simp [hsq_pos.ne']
      calc Real.sqrt x * (Real.sqrt x * (Real.exp δ * (hannHat δ 1).re - 1) -
              Real.exp (δ / 2) * hannBoxSum δ (t + δ) boxes +
              Real.exp (δ / 2) * tailE + 2 / Real.sqrt x +
              Real.exp (-(3 / 2 : ℝ) * δ) * leftEdgeConst δ / x ^ 2)
          = (Real.sqrt x * Real.sqrt x) * (Real.exp δ * (hannHat δ 1).re - 1) -
              Real.sqrt x * Real.exp (δ / 2) * hannBoxSum δ (t + δ) boxes +
              Real.sqrt x * Real.exp (δ / 2) * tailE +
              Real.sqrt x * (2 / Real.sqrt x) +
              Real.sqrt x * (Real.exp (-(3 / 2 : ℝ) * δ) / x ^ 2) * leftEdgeConst δ := by ring
        _ = _ := by rw [hsq_sq, h2]; ring
    rw [hmul_lhs] at hup_mul
    linarith [hSandHi, hEFp, hup_mul]

/-- Specialization of `psiBoundOn_of_validWideZeroList_OAI_RH_tight` to `Buthe.ValidZeroList`. -/
theorem psiBoundOn_of_validZeroList_OAI_RH_tight
    {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 10)
    {H : ℕ} (hH : 530 ≤ (H : ℝ)) (hκ : Real.pi ^ 2 + δ ^ 2 / 4 < (δ * (H : ℝ)) ^ 2)
    {boxes : List Buthe.ZeroBox} (hval : Buthe.ValidZeroList 0 H boxes)
    {lo hi : ℕ} (hlo : 1 ≤ lo)
    (hBound : ∀ x : ℝ, (lo : ℝ) < x → x ≤ (hi : ℝ) →
      let t := Real.log x
      let Tmax := max |Real.log (lo : ℝ) - δ| |Real.log (hi : ℝ) + δ|
      let q : ℝ := (boxes.map fun b => (b.multiplicity : ℝ)).sum
      let tailE := hannTailConstSub δ H q + hannMidErrConstWeighted δ boxes Tmax
      Real.sqrt x * (Real.exp δ * (hannHat δ 1).re - 1) -
          Real.exp (δ / 2) * hannBoxSum δ (t + δ) boxes +
          Real.exp (δ / 2) * tailE + 2 / Real.sqrt x +
          Real.exp (-(3 / 2 : ℝ) * δ) * leftEdgeConst δ / x ^ 2 ≤ 47 / 50 ∧
      Real.sqrt x * (1 - Real.exp (-δ) * (hannHat δ 1).re) +
          Real.exp (-(δ / 2)) * hannBoxSum δ (t - δ) boxes +
          Real.exp (-(δ / 2)) * tailE + 2 / Real.sqrt x +
          Real.exp ((3 / 2 : ℝ) * δ) * leftEdgeConst δ / x ^ 2 ≤ 47 / 50) :
    Buthe.PsiBoundOn lo hi :=
  psiBoundOn_of_validWideZeroList_OAI_RH_tight hδ hδ_le hH hκ
    (ValidWideZeroList.of_validZeroList hval) hlo hBound

end
end Buthe.Opt.Stage3ExplicitFormula
