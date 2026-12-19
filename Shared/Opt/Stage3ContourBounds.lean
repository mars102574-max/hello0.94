import Mathlib.NumberTheory.LSeries.RiemannZetaLogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Opt.Stage3Perron
import Opt.OAIRHBridge
import OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle
import Zeta.ArgZeta.PartialFraction
import Zeta.ArgZeta.Explicit
import Zeta.ArgZeta.Littlewood
import Zeta.ArgZeta.ShiftIdentity
import Zeta.Gamma.DigammaStirling
import Zeta.Gamma.TrigammaDecay
import Zeta.RiemannVonMangoldt.Main
import Zeta.RiemannSiegel.Theta
import Zeta.Gram.ZeroCounting
import Zeta.Hadamard.CartanMinModulus

/-!
# Stage 3 Contour Estimates, Explicit Zero-Counting Bound & `s = 0` Residue Bound

Provides all analytic contour bounds needed by `Opt/Stage3ExplicitFormula.lean` to shift the
Hann-smoothed Perron integral from `Re(s) = 2` to `Re(s) = -3/2` under OpenAI Family 384 (`RH`):

1. **Critical-line & conjugation symmetries (`riemannXiZeros_re_eq_half`, `exists_equiv_riemannXiZeros_conj`)**:
   - Every `ρᵢ = riemannXiZeros i` has `(ρᵢ).re = 1 / 2` via `OAIRHBridge.riemannHypothesis_OAI`.
   - `ρ ↦ conj ρ` is an involution on `RiemannXiZerosIndex`.
2. **Explicit Zero-Counting Upper Bound (`riemannZeta_N_le_explicit`)**:
   For all `T ≥ 530`,
   $$N(T) \;\le\; \frac{T + 1}{2\pi}\log\!\left(\frac{T + 1}{2\pi}\right) + 7.$$
3. **Pole Residue at `s = 0` (`norm_logDeriv_riemannZeta_zero_le`)**:
   `‖logDeriv riemannZeta 0‖ ≤ 2` (proved in ~40 lines via `logDeriv_riemannZeta_eq`,
   `hadamardConst_add_tsum_re_inv_riemannXiZeros_eq_zero`, and `norm_digamma_sub_log_le'` at `s = 1`).
4. **Left Vertical Edge on `Re(s) = -3/2` (`norm_left_edge_le`)**:
   Since `Re(s) = -3/2 > -2`, there are NO trivial zeros in `[-3/2, 2]`, `1 - s = 5/2 - iy` lies
   in the absolute convergence region `Re > 1`, `‖tan(π(5/2 - iy)/2)‖ = 1` identically, and the
   entire left-edge integral is bounded by `exp(-(3/2) t) * leftEdgeConst δ` (`O(x^{-3/2})`).
5. **Zero-Free Horizontal Edges (`exists_good_heights_horizontal_tendsto_zero`)**:
   Pigeonhole choice of `H_k ∈ [k, k + 1]` avoiding all `|(ρᵢ).im|` with margin `Ω(1 / (k log k))`
   so `‖logDeriv ζ(x ± i H_k)‖ = O((k log k)²)` and horizontal edges decay as `O((log k)² / k²) → 0`.

ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`.
-/

namespace Buthe.Opt.Stage3ContourBounds

open Complex Real MeasureTheory Filter Set Topology ArithmeticFunction
open Buthe.Opt.Stage3Perron Buthe.Opt.OAIRHBridge
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Real

noncomputable section

/-! ### 1. Critical-Line & Conjugation Symmetries of `riemannXiZeros` -/

lemma riemannXiZeros_eq_zero (i : RiemannXiZerosIndex) :
    riemannXi (riemannXiZeros i) = 0 := by
  have hsupp : MeromorphicOn.divisor riemannXi ⊤ (riemannXiZeros i) ≠ 0 :=
    Function.mem_support.mp i.1.2
  rw [divisor_eq_analyticOrderNatAt analyticOnNhd_riemannXi] at hsupp
  have hord_pos : 0 < analyticOrderNatAt riemannXi (riemannXiZeros i) := by
    exact Nat.pos_of_ne_zero (by exact_mod_cast hsupp)
  have hord_ne : analyticOrderAt riemannXi (riemannXiZeros i) ≠ 0 := by
    intro h0
    have : analyticOrderNatAt riemannXi (riemannXiZeros i) = 0 := by
      simp [analyticOrderNatAt, h0]
    omega
  exact ((analyticOnNhd_riemannXi _ (Set.mem_univ _)).analyticOrderAt_ne_zero).mp hord_ne

lemma riemannXiZeros_zeta_eq_zero (i : RiemannXiZerosIndex) :
    riemannZeta (riemannXiZeros i) = 0 :=
  (riemannXi_eq_zero_iff (riemannXiZeros_re_pos i) (riemannXiZeros_re_lt_one i)).mp
    (riemannXiZeros_eq_zero i)

lemma riemannXiZeros_im_ne_zero (i : RiemannXiZerosIndex) :
    (riemannXiZeros i).im ≠ 0 := fun him =>
  riemannXi_ne_zero_of_im_eq_zero him (riemannXiZeros_eq_zero i)

/-- Under OpenAI Family 384 (`RiemannHypothesis`), every zero of `ξ` lies on `Re(s) = 1/2`. -/
theorem riemannXiZeros_re_eq_half (i : RiemannXiZerosIndex) :
    (riemannXiZeros i).re = 1 / 2 := by
  have hre0 := riemannXiZeros_re_pos i
  have hre1 := riemannXiZeros_re_lt_one i
  exact riemannHypothesis_OAI (riemannXiZeros i) (riemannXiZeros_zeta_eq_zero i)
    (fun ⟨n, hn⟩ => by
      have := congrArg Complex.re hn
      simp at this; linarith)
    (fun h1 => by
      have := congrArg Complex.re h1
      simp at this; linarith)

lemma divisor_riemannXi_conj (z : ℂ) :
    MeromorphicOn.divisor riemannXi ⊤ (starRingEnd ℂ z) = MeromorphicOn.divisor riemannXi ⊤ z := by
  have hf : AnalyticOnNhd ℂ riemannXi ⊤ := analyticOnNhd_riemannXi
  rw [divisor_eq_analyticOrderNatAt hf, divisor_eq_analyticOrderNatAt hf]
  simp only [analyticOrderNatAt, analyticOrderAt_riemannXi_conj]

/-- Conjugation involution on `RiemannXiZerosIndex`: `riemannXiZeros (e i) = conj (riemannXiZeros i)`. -/
theorem exists_equiv_riemannXiZeros_conj :
    ∃ e : RiemannXiZerosIndex ≃ RiemannXiZerosIndex,
      ∀ i, riemannXiZeros (e i) = starRingEnd ℂ (riemannXiZeros i) := by
  let F : (MeromorphicOn.divisor riemannXi ⊤).support →
      (MeromorphicOn.divisor riemannXi ⊤).support :=
    fun a => ⟨starRingEnd ℂ (a : ℂ), by
      rw [Function.mem_support, divisor_riemannXi_conj]
      exact Function.mem_support.mp a.2⟩
  have hFinv : Function.Involutive F := fun a => by
    apply Subtype.ext
    change starRingEnd ℂ (starRingEnd ℂ (a : ℂ)) = (a : ℂ)
    exact Complex.conj_conj _
  let eSupp := hFinv.toPerm F
  have hfib : ∀ a : (MeromorphicOn.divisor riemannXi ⊤).support,
      (MeromorphicOn.divisor riemannXi ⊤ (a : ℂ)).toNat =
        (MeromorphicOn.divisor riemannXi ⊤ (eSupp a : ℂ)).toNat := fun a => by
    change (MeromorphicOn.divisor riemannXi ⊤ (a : ℂ)).toNat =
      (MeromorphicOn.divisor riemannXi ⊤ (starRingEnd ℂ (a : ℂ))).toNat
    rw [divisor_riemannXi_conj]
  refine ⟨Equiv.sigmaCongr eSupp (fun a => finCongr (hfib a)), ?_⟩
  rintro ⟨a, k⟩
  rfl

/-! ### 2. Explicit Zero-Counting Upper Bound `N(T) ≤ ((T+1)/2π) log ((T+1)/2π) + 7` -/

/-- For all `T ≥ 530`, `N(T) ≤ ((T + 1) / (2π)) * log ((T + 1) / (2π)) + 7`. -/
theorem riemannZeta_N_le_explicit {T : ℝ} (hT : 530 ≤ T) :
    riemannZeta.N T ≤ ((T + 1) / (2 * Real.pi)) * Real.log ((T + 1) / (2 * Real.pi)) + 7 := by
  have h168 : 168 * Real.pi < T := by nlinarith [Real.pi_lt_d4]
  have hTpos : 0 < T := by linarith
  have hT1 : T < T + 1 := by linarith
  -- Step 1: On `Ioc T (T + 1)`, a.e. `t` avoids all zero ordinates, so `N(t) = θ(t)/π + 1 + S(t)`.
  have hfin_im : (Complex.im '' (Rectangle (-1) (2 + I * ((T + 1 : ℝ) : ℂ)) ∩
      {s : ℂ | riemannZeta s = 0 ∧ 0 < s.im})).Finite := by
    have hcomp : IsCompact (Rectangle (-1) (2 + I * ((T + 1 : ℝ) : ℂ))) :=
      isCompact_uIcc.reProdIm isCompact_uIcc
    exact ((riemannZeta.zeroes_on_Compact_finite' hcomp).subset
      (fun z hz => ⟨hz.1, hz.2.1⟩)).image Complex.im
  have hae_ne : ∀ᵐ t ∂(volume : Measure ℝ),
      t ∈ Set.Icc T (T + 1) → ∀ s : ℂ, s.im = t → riemannZeta s ≠ 0 := by
    have hcomp_ae : ∀ᵐ t ∂(volume : Measure ℝ),
        t ∉ Complex.im '' (Rectangle (-1) (2 + I * ((T + 1 : ℝ) : ℂ)) ∩
          {s : ℂ | riemannZeta s = 0 ∧ 0 < s.im}) :=
      compl_mem_ae_iff.mpr (hfin_im.measure_zero volume)
    filter_upwards [hcomp_ae] with t ht htI s hsim hz0
    apply ht
    refine ⟨s, ⟨?_, hz0, by linarith [htI.1]⟩, hsim⟩
    have hre := riemannZeta_re_mem_Ioo_of_eq_zero_of_im_ne_zero hz0 (by linarith [htI.1])
    rw [mem_Rect (by simp; norm_num) (by simp; linarith)]
    simp only [Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im, neg_zero,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.add_im, Complex.mul_im, one_mul,
      show ((2 : ℂ)).re = 2 by norm_num, show ((2 : ℂ)).im = 0 by norm_num]
    exact ⟨by linarith [hre.1], by linarith [hre.2], by linarith [htI.1], by linarith [htI.2]⟩
  -- Step 2: Pointwise a.e. inequality `N(T) ≤ θ(T + 1)/π + 1 + S(t)` on `Icc T (T + 1)`.
  have hθ_mono : ∀ t ∈ Set.Icc T (T + 1), riemannSiegelTheta t ≤ riemannSiegelTheta (T + 1) := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact le_rfl
    · exact (strictMonoOn_riemannSiegelTheta_gramDomain
        (show (7 : ℝ) ≤ t by linarith [ht.1])
        (show (7 : ℝ) ≤ T + 1 by linarith) hlt).le
  have hInt_S : IntervalIntegrable argZeta volume T (T + 1) :=
    intervalIntegrable_argZeta hTpos hT1.le
  have hInt_rhs : IntervalIntegrable (fun t : ℝ => riemannSiegelTheta (T + 1) / Real.pi + 1 + argZeta t)
      volume T (T + 1) :=
    intervalIntegrable_const.add hInt_S
  have hmono_ae : (fun _ : ℝ => riemannZeta.N T) ≤ᵐ[volume.restrict (Set.Icc T (T + 1))]
      fun t : ℝ => riemannSiegelTheta (T + 1) / Real.pi + 1 + argZeta t := by
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hae_ne] with t hne htI
    have hNle : riemannZeta.N T ≤ riemannZeta.N t := riemannZeta.N_mono htI.1
    have hNeq : riemannZeta.N t = riemannSiegelTheta t / Real.pi + 1 + argZeta t :=
      riemannZeta.N_eq (by linarith [htI.1]) (hne htI)
    have hθle : riemannSiegelTheta t / Real.pi ≤ riemannSiegelTheta (T + 1) / Real.pi :=
      div_le_div_of_nonneg_right (hθ_mono t htI) Real.pi_pos.le
    linarith
  have hInt_le := intervalIntegral.integral_mono_ae_restrict hT1.le intervalIntegrable_const hInt_rhs hmono_ae
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add intervalIntegrable_const hInt_S,
    intervalIntegral.integral_const, smul_eq_mul] at hInt_le
  have hSub1 : T + 1 - T = 1 := by ring
  rw [hSub1, one_mul, one_mul] at hInt_le
  -- Step 3: Bound `∫ S(t)` via `norm_integral_argZeta_le_five_unconditional` and `θ(T + 1)` via Stirling.
  have hS_bound : ∫ t in T..(T + 1), argZeta t ≤ 5 + 0.128 * Real.log ((T + 1) / (2 * Real.pi)) :=
    (le_abs_self _).trans (norm_integral_argZeta_le_five_unconditional h168 hT1)
  have hθ_bound := (abs_le.mp (Zeta.RiemannSiegel.abs_riemannSiegelTheta_sub_leading_le'
    (t := T + 1) (by nlinarith [Real.pi_lt_d4]))).2
  have hθ_div : riemannSiegelTheta (T + 1) / Real.pi ≤
      ((T + 1) / (2 * Real.pi)) * Real.log ((T + 1) / (2 * Real.pi)) - (T + 1) / (2 * Real.pi) - 1 / 8 +
        101 / (4800 * Real.pi * (T + 1)) := by
    rw [Zeta.RiemannSiegel.leadingTheta] at hθ_bound
    have hdiv := div_le_div_of_nonneg_right (show riemannSiegelTheta (T + 1) ≤
      (T + 1) / 2 * Real.log ((T + 1) / (2 * Real.pi)) - (T + 1) / 2 - Real.pi / 8 +
        101 / (4800 * (T + 1)) by linarith) Real.pi_pos.le
    convert hdiv using 1
    field_simp [Real.pi_ne_zero]
  set u : ℝ := (T + 1) / (2 * Real.pi)
  have hu_ge : 80 ≤ u := by
    dsimp only [u]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_d4]
  have hlog_le_u : Real.log u ≤ u :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have htiny : 101 / (4800 * Real.pi * (T + 1)) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_gt_three]
  linarith

/-! ### 3. Explicit Bound `‖logDeriv riemannZeta 0‖ ≤ 2` -/

private lemma eulerMascheroni_bounds :
    (1 / 4 : ℝ) ≤ Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant ≤ 3 / 4 := by
  have h := Complex.Stirling.norm_digamma_sub_log_le' (a := 1) one_pos (1 : ℂ) (by simp)
  rw [Complex.digamma_one, Complex.log_one, sub_zero, mul_one, norm_one, one_zpow, mul_one] at h
  have hnorm : ‖(-(Real.eulerMascheroniConstant : ℂ) + (2 : ℂ)⁻¹)‖ =
      |-Real.eulerMascheroniConstant + 1 / 2| := by
    have heq : -(Real.eulerMascheroniConstant : ℂ) + (2 : ℂ)⁻¹ =
        ((-Real.eulerMascheroniConstant + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm] at h
  have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hcoef : (1 / 12 : ℝ) + 3 / (2 * Real.pi ^ 2 * 1) ≤ 1 / 4 := by
    have : 3 / (2 * Real.pi ^ 2 * 1) ≤ 1 / 6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have habs : |-Real.eulerMascheroniConstant + 1 / 2| ≤ 1 / 4 := h.trans hcoef
  rw [abs_le] at habs
  exact ⟨by linarith, by linarith⟩

private lemma log_pi_bounds : (11 / 10 : ℝ) ≤ Real.log Real.pi ∧ Real.log Real.pi ≤ 6 / 5 := by
  constructor
  · rw [← Real.exp_le_exp, Real.exp_log Real.pi_pos]
    -- `exp(1.1) = exp(1) * exp(0.1) < 2.7183 * 1.12 = 3.0445 < 3.1415 < π`
    have h1 : Real.exp (1 / 10 : ℝ) ≤ 115 / 100 := by
      have h := Real.exp_bound (x := (1 / 10 : ℝ)) (by norm_num) (n := 2) (by norm_num)
      rw [Finset.sum_range_succ, Finset.sum_range_one] at h
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
        Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h
      linarith [(abs_le.mp h).2]
    have h2 : Real.exp (11 / 10 : ℝ) = Real.exp 1 * Real.exp (1 / 10 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    rw [h2]
    nlinarith [Real.exp_one_lt_d9, Real.pi_gt_d4, Real.exp_pos (1 / 10 : ℝ)]
  · rw [← Real.exp_le_exp, Real.exp_log Real.pi_pos]
    -- `π < 3.1416 < 2.71828 * 1.2 = 3.2619 < exp(1) * (1 + 0.2) ≤ exp(1.2)`
    have h1 : (12 / 10 : ℝ) ≤ Real.exp (2 / 10 : ℝ) := by
      linarith [Real.add_one_le_exp (2 / 10 : ℝ)]
    have h2 : Real.exp (6 / 5 : ℝ) = Real.exp 1 * Real.exp (2 / 10 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    rw [h2]
    nlinarith [Real.exp_one_gt_d9, Real.pi_lt_d4]

/-- Exact relation `logDeriv ζ(0) = ξ'/ξ(0) + 1 + ½ log π - ½ ψ(1)`. -/
private lemma logDeriv_riemannZeta_zero_eq :
    logDeriv riemannZeta 0 =
      logDeriv riemannXi 0 + 1 + 1 / 2 * (Real.log Real.pi : ℂ) - 1 / 2 * Complex.digamma 1 := by
  -- Evaluate `logDeriv_riemannZeta_eq` along `x : ℝ → 0⁺` in `(0, 1/4]`.
  have hLHS : Tendsto (fun x : ℝ => logDeriv riemannZeta (x : ℂ)) (𝓝[>] (0 : ℝ))
      (𝓝 (logDeriv riemannZeta 0)) := by
    have hζ0 : riemannZeta 0 ≠ 0 := by rw [riemannZeta_zero]; norm_num
    have hAn : AnalyticAt ℂ riemannZeta 0 := by
      have hOpen : DifferentiableOn ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
        fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt
      exact hOpen.analyticAt (isOpen_compl_singleton.mem_nhds (by norm_num))
    have hCont : ContinuousAt (logDeriv riemannZeta) 0 :=
      (hAn.deriv.div hAn hζ0).continuousAt
    exact hCont.tendsto.comp ((Complex.continuous_ofReal.continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
  -- Right-hand side limit as `x → 0⁺`
  have hDig : Tendsto (fun x : ℝ => Complex.digamma ((x : ℂ) / 2 + 1)) (𝓝[>] (0 : ℝ))
      (𝓝 (Complex.digamma 1)) := by
    have hAnΓ : AnalyticAt ℂ Complex.Gamma 1 := by
      have hOpen : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} :=
        fun z hz => (differentiableAt_Gamma_of_re_pos hz).differentiableWithinAt
      exact hOpen.analyticAt ((Complex.isOpen_re_gt 0).mem_nhds (by simp))
    have hContD : ContinuousAt Complex.digamma 1 := by
      rw [Complex.digamma_def]
      exact (hAnΓ.deriv.div hAnΓ (Complex.Gamma_ne_zero_of_re_pos (by simp))).continuousAt
    have hArg : Tendsto (fun x : ℝ => (x : ℂ) / 2 + 1) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hc : Continuous (fun x : ℝ => (x : ℂ) / 2 + 1) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact hContD.tendsto.comp hArg
  have hInv : Tendsto (fun x : ℝ => -1 / ((x : ℂ) - 1)) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
    have hc : ContinuousAt (fun x : ℝ => -1 / ((x : ℂ) - 1)) 0 := by
      refine ContinuousAt.div continuousAt_const ?_ (by norm_num)
      exact Complex.continuous_ofReal.continuousAt.sub continuousAt_const
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  -- Zero sum `∑' i, (1/(x - ρᵢ) + 1/ρᵢ) → 0` as `x → 0⁺`
  have hSum0 : Tendsto (fun x : ℝ => ∑' i : RiemannXiZerosIndex,
      (1 / ((x : ℂ) - riemannXiZeros i) + 1 / riemannXiZeros i)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    set S2 : ℝ := ∑' i : RiemannXiZerosIndex, ‖(riemannXiZeros i)⁻¹‖ ^ 2
    have hbound : ∀ᶠ (x : ℝ) in 𝓝[>] (0 : ℝ),
        ‖∑' i : RiemannXiZerosIndex, (1 / ((x : ℂ) - riemannXiZeros i) + 1 / riemannXiZeros i)‖ ≤
          2 * x * S2 := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
      have hne : ∀ i, (x : ℂ) ≠ riemannXiZeros i := fun i h =>
        riemannXiZeros_im_ne_zero i (by rw [← h]; simp)
      have hpt : ∀ i : RiemannXiZerosIndex,
          ‖1 / ((x : ℂ) - riemannXiZeros i) + 1 / riemannXiZeros i‖ ≤
            2 * x * ‖(riemannXiZeros i)⁻¹‖ ^ 2 := by
        intro i
        set ρ := riemannXiZeros i
        have hρ0 : ρ ≠ 0 := riemannXiZeros_ne_zero i
        have hre : ρ.re = 1 / 2 := riemannXiZeros_re_eq_half i
        have hxρ : (x : ℂ) - ρ ≠ 0 := sub_ne_zero.mpr (hne i)
        have hterm : 1 / ((x : ℂ) - ρ) + 1 / ρ = (x : ℂ) * ρ⁻¹ * ((x : ℂ) - ρ)⁻¹ := by
          field_simp [hρ0, hxρ]; ring
        have hge : ‖ρ‖ / 2 ≤ ‖(x : ℂ) - ρ‖ := by
          have hsq : (‖ρ‖ / 2) ^ 2 ≤ ‖(x : ℂ) - ρ‖ ^ 2 := by
            rw [div_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
            simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
              zero_sub, neg_mul, mul_neg, neg_neg, hre]
            nlinarith [hx.1, hx.2, sq_nonneg ρ.im]
          nlinarith [norm_nonneg ρ, norm_nonneg ((x : ℂ) - ρ)]
        have hinv : ‖((x : ℂ) - ρ)⁻¹‖ ≤ 2 * ‖ρ⁻¹‖ := by
          rw [norm_inv, norm_inv, show 2 * ‖ρ‖⁻¹ = (‖ρ‖ / 2)⁻¹ by rw [inv_div]; ring]
          exact inv_anti₀ (by positivity [norm_pos_iff.mpr hρ0]) hge
        calc ‖1 / ((x : ℂ) - ρ) + 1 / ρ‖
            = ‖(x : ℂ)‖ * ‖ρ⁻¹‖ * ‖((x : ℂ) - ρ)⁻¹‖ := by rw [hterm, norm_mul, norm_mul]
          _ = x * ‖ρ⁻¹‖ * ‖((x : ℂ) - ρ)⁻¹‖ := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1]
          _ ≤ x * ‖ρ⁻¹‖ * (2 * ‖ρ⁻¹‖) :=
              mul_le_mul_of_nonneg_left hinv (mul_nonneg hx.1.le (norm_nonneg _))
          _ = 2 * x * ‖ρ⁻¹‖ ^ 2 := by ring
      calc ‖∑' i, (1 / ((x : ℂ) - riemannXiZeros i) + 1 / riemannXiZeros i)‖
          ≤ ∑' i, ‖1 / ((x : ℂ) - riemannXiZeros i) + 1 / riemannXiZeros i‖ :=
            norm_tsum_le_tsum_norm (summable_partial_fraction hne).norm
        _ ≤ ∑' i, (2 * x * ‖(riemannXiZeros i)⁻¹‖ ^ 2) :=
            Summable.tsum_le_tsum hpt (summable_partial_fraction hne).norm
              (summable_inv_norm_sq_riemannXiZeros.mul_left _)
        _ = 2 * x * S2 := tsum_mul_left
    have h0 : Tendsto (fun x : ℝ => 2 * x * S2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun x : ℝ => 2 * x * S2) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm' hbound h0
  -- Combine via `logDeriv_riemannZeta_eq` and `Complex.digamma_apply_add_one`
  have hRHS : Tendsto (fun x : ℝ => logDeriv riemannZeta (x : ℂ)) (𝓝[>] (0 : ℝ))
      (𝓝 (logDeriv riemannXi 0 + 1 + 1 / 2 * (Real.log Real.pi : ℂ) - 1 / 2 * Complex.digamma 1)) := by
    have hcomb := (((tendsto_const_nhds (x := logDeriv riemannXi 0)).add hInv).add
      (tendsto_const_nhds (x := (1 / 2 : ℂ) * (Real.log Real.pi : ℂ)))).sub (hDig.const_mul (1 / 2 : ℂ)) |>.add hSum0
    simp only [add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
    have hre : 0 < ((x : ℂ)).re := by simpa using hx.1
    have hx1 : (x : ℂ) ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith [hx.2]
    have hne : ∀ i, (x : ℂ) ≠ riemannXiZeros i := fun i h =>
      riemannXiZeros_im_ne_zero i (by rw [← h]; simp)
    have hD1 := Complex.digamma_apply_add_one ((x : ℂ) / 2) fun m hm => by
      have := congrArg Complex.re hm; simp at this; linarith [hx.1]
    have hEq := logDeriv_riemannZeta_eq hre hx1 hne
    rw [hEq]
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
    have hcancel : -1 / (x : ℂ) - 1 / 2 * Complex.digamma ((x : ℂ) / 2) =
        -(1 / 2 * Complex.digamma ((x : ℂ) / 2 + 1)) := by
      rw [hD1]; field_simp [hxc]; ring
    linear_combination -hcancel
  exact tendsto_nhds_unique hLHS hRHS

/-- Explicit bound `‖logDeriv riemannZeta 0‖ ≤ 2` using OpenAI Family 384 (`Re ρᵢ = 1/2`),
    `hadamardConst_add_tsum_re_inv_riemannXiZeros_eq_zero`, and `logDeriv_riemannZeta_eq` at `s = 2`. -/
theorem norm_logDeriv_riemannZeta_zero_le : ‖logDeriv riemannZeta 0‖ ≤ 2 := by
  -- Step 1: `logDeriv riemannZeta 0` is real (from `riemannZeta_conj` or `logDeriv_riemannZeta_zero_eq`).
  have hBreal : (logDeriv riemannXi 0).im = 0 := by
    obtain ⟨B, hB⟩ := riemannXi_eq_hadamard_product
    have hrep : ∀ s, riemannXi s = Complex.exp (Complex.log (1 / 2) + B * s) *
        riemannXiCanonicalProduct riemannXiZeros s := fun s => by
      rw [hB s, Complex.exp_add, Complex.exp_log (by norm_num)]
    have hde : HasDerivAt (fun s : ℂ => Complex.log (1 / 2) + (B : ℂ) * s) (B : ℂ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (B : ℂ)).const_add (Complex.log (1 / 2))
    rw [logDeriv_riemannXi_zero_eq_deriv (by fun_prop) hrep, hde.deriv]
    simp
  have hIm0 : (logDeriv riemannZeta 0).im = 0 := by
    rw [logDeriv_riemannZeta_zero_eq, Complex.digamma_one]
    simp [hBreal]
  -- Step 2: Real part at `s = 0`: `Re(logDeriv ζ(0)) = 1 + ½ log π + ½ γ - ∑' Re(1/ρᵢ)`
  set S_inv : ℝ := ∑' i : RiemannXiZerosIndex, ((riemannXiZeros i)⁻¹).re
  set S_two : ℝ := ∑' i : RiemannXiZerosIndex, ((2 - riemannXiZeros i)⁻¹).re
  have hκ0 := hadamardConst_add_tsum_re_inv_riemannXiZeros_eq_zero
  have hRe0 : (logDeriv riemannZeta 0).re =
      1 + 1 / 2 * Real.log Real.pi + 1 / 2 * Real.eulerMascheroniConstant - S_inv := by
    rw [logDeriv_riemannZeta_zero_eq, Complex.digamma_one]
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
      show ((1 : ℂ) / 2).re = 1 / 2 by norm_num,
      show ((1 : ℂ) / 2).im = 0 by norm_num, mul_zero, sub_zero]
    linarith [hκ0]
  -- Step 3: Evaluate `logDeriv_riemannZeta_eq` at `s = 2` to bound `S_two`.
  have hne2 : ∀ i, (2 : ℂ) ≠ riemannXiZeros i := fun i h => by
    have := congrArg Complex.re h; simp [riemannXiZeros_re_eq_half i] at this; norm_num at this
  have hEq2 := logDeriv_riemannZeta_eq (s := 2) (by norm_num) (by norm_num) hne2
  rw [show (2 : ℂ) / 2 = 1 by norm_num, Complex.digamma_one] at hEq2
  have hRe2_nonpos : (logDeriv riemannZeta 2).re ≤ 0 := by
    have hL := LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := 2) (by norm_num)
    have hSum := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := 2) (by norm_num)
    have hneg : -(logDeriv riemannZeta 2).re = (LSeries (fun n => (Λ n : ℂ)) 2).re := by
      rw [hL, logDeriv_apply, neg_div, Complex.neg_re]
    have hpos : 0 ≤ (LSeries (fun n => (Λ n : ℂ)) 2).re := by
      rw [LSeries, ← Complex.reCLM_apply, ContinuousLinearMap.map_tsum _ hSum]
      refine tsum_nonneg fun n => ?_
      by_cases h0 : n = 0
      · subst h0; simp [LSeries.term]
      · simp only [LSeries.term, h0, ↓reduceIte, Complex.reCLM_apply]
        have hcp : (n : ℂ) ^ (2 : ℂ) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by
          push_cast; norm_cast
        rw [hcp]
        have : ((Λ n : ℂ) / (((n : ℝ) ^ 2 : ℝ) : ℂ)).re = Λ n / (n : ℝ) ^ 2 := by
          rw [← Complex.ofReal_div, Complex.ofReal_re]
        rw [this]
        exact div_nonneg vonMangoldt_nonneg (sq_nonneg _)
    linarith
  have hSumTwo : Summable (fun i : RiemannXiZerosIndex => ((2 - riemannXiZeros i)⁻¹).re) :=
    summable_re_inv_riemannXiZeros_sub hne2
  have hRe2_eq : (logDeriv riemannZeta 2).re =
      -(3 / 2 : ℝ) + 1 / 2 * Real.log Real.pi + 1 / 2 * Real.eulerMascheroniConstant + S_two := by
    have h := congrArg Complex.re hEq2
    have hsum_re : (∑' i, (1 / ((2 : ℂ) - riemannXiZeros i) + 1 / riemannXiZeros i)).re =
        S_two + S_inv := by
      rw [← Complex.reCLM_apply, ContinuousLinearMap.map_tsum _ (summable_partial_fraction hne2)]
      simp only [Complex.reCLM_apply, Complex.add_re, one_div]
      exact hSumTwo.tsum_add summable_re_inv_riemannXiZeros
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, Complex.neg_im,
      show ((1 : ℂ) / 2).re = 1 / 2 by norm_num,
      show ((1 : ℂ) / 2).im = 0 by norm_num,
      show ((1 : ℂ) / ((2 : ℂ) - 1)).re = 1 by norm_num, mul_zero, sub_zero] at h
    rw [hsum_re] at h
    linarith [hκ0]
  -- Step 4: Under RH (`Re ρᵢ = 1/2`), `0 ≤ Re(1/ρᵢ) ≤ 3 * Re(1/(2 - ρᵢ))` pointwise!
  have hSinv_nonneg : 0 ≤ S_inv := by
    refine tsum_nonneg fun i => ?_
    rw [Complex.inv_re, riemannXiZeros_re_eq_half i]
    exact div_nonneg (by norm_num) (Complex.normSq_nonneg _)
  have hSinv_le : S_inv ≤ 3 * S_two := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun i => ?_) summable_re_inv_riemannXiZeros (hSumTwo.mul_left 3)
    rw [Complex.inv_re, Complex.inv_re, Complex.normSq_apply, Complex.normSq_apply]
    have hre := riemannXiZeros_re_eq_half i
    set γ := (riemannXiZeros i).im
    have h2re : ((2 : ℂ) - riemannXiZeros i).re = 3 / 2 := by simp [hre]; norm_num
    have h2im : ((2 : ℂ) - riemannXiZeros i).im = -γ := by simp [γ]
    rw [hre, h2re, h2im]
    have h1 : (0 : ℝ) < 1 / 2 * (1 / 2) + γ * γ := by nlinarith [sq_nonneg γ]
    have h2 : (0 : ℝ) < 9 / 4 + γ ^ 2 := by nlinarith [sq_nonneg γ]
    rw [div_le_iff₀ h1]
    have h3 : 3 * (3 / 2 / (3 / 2 * (3 / 2) + -γ * -γ)) * (1 / 2 * (1 / 2) + γ * γ) =
        (9 / 2 * (1 / 4 + γ ^ 2)) / (9 / 4 + γ ^ 2) := by ring
    rw [h3, le_div_iff₀ h2]
    nlinarith [sq_nonneg γ]
  -- Step 5: Assemble `|Re(logDeriv ζ(0))| ≤ 2`
  have ⟨hγlo, hγhi⟩ := eulerMascheroni_bounds
  have ⟨hπlo, hπhi⟩ := log_pi_bounds
  have hnorm_eq : ‖logDeriv riemannZeta 0‖ = |(logDeriv riemannZeta 0).re| := by
    have heq : logDeriv riemannZeta 0 = ((logDeriv riemannZeta 0).re : ℂ) :=
      Complex.ext rfl (by simp [hIm0])
    conv_lhs => rw [heq]
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, abs_le]
  constructor <;> linarith

/-! ### 4. Left Vertical Edge Bound on `Re(s) = -3/2` -/

/-- Exact identity `‖tan(π (5/2 - iy) / 2)‖ = 1` for every `y : ℝ`. -/
theorem norm_tan_five_pi_div_four_sub (y : ℝ) :
    ‖Complex.tan ((Real.pi : ℂ) * ((5 / 2 : ℂ) - (y : ℂ) * I) / 2)‖ = 1 := by
  set v : ℝ := Real.pi * y / 2
  have hz : (Real.pi : ℂ) * ((5 / 2 : ℂ) - (y : ℂ) * I) / 2 =
      ((5 * Real.pi / 4 : ℝ) : ℂ) - ((v : ℂ) * I) := by
    dsimp only [v]; push_cast; ring
  rw [hz, Complex.tan_eq_sin_div_cos, Complex.sin_sub, Complex.cos_sub]
  have hsin5 : Complex.sin ((5 * Real.pi / 4 : ℝ) : ℂ) = (-(Real.sqrt 2 / 2) : ℝ) := by
    rw [← Complex.ofReal_sin]
    congr 1
    rw [show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_four]
  have hcos5 : Complex.cos ((5 * Real.pi / 4 : ℝ) : ℂ) = (-(Real.sqrt 2 / 2) : ℝ) := by
    rw [← Complex.ofReal_cos]
    congr 1
    rw [show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_four]
  rw [hsin5, hcos5, Complex.cos_mul_I, Complex.sin_mul_I]
  have hcosh : Complex.cosh (v : ℂ) = (Real.cosh v : ℂ) := (Complex.ofReal_cosh v).symm
  have hsinh : Complex.sinh (v : ℂ) = (Real.sinh v : ℂ) := (Complex.ofReal_sinh v).symm
  rw [hcosh, hsinh]
  set c : ℂ := (((-(Real.sqrt 2 / 2)) : ℝ) : ℂ)
  have hc0 : c ≠ 0 := by
    dsimp only [c]; exact Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (by positivity))
  have hnum : c * (Real.cosh v : ℂ) - c * ((Real.sinh v : ℂ) * I) =
      c * ((Real.cosh v : ℂ) - (Real.sinh v : ℂ) * I) := by ring
  have hden : c * (Real.cosh v : ℂ) + c * ((Real.sinh v : ℂ) * I) =
      c * ((Real.cosh v : ℂ) + (Real.sinh v : ℂ) * I) := by ring
  change ‖(c * (Real.cosh v : ℂ) - c * ((Real.sinh v : ℂ) * I)) /
      (c * (Real.cosh v : ℂ) + c * ((Real.sinh v : ℂ) * I))‖ = 1
  rw [hnum, hden, mul_div_mul_left _ _ hc0, norm_div]
  have hne : ‖(Real.cosh v : ℂ) + (Real.sinh v : ℂ) * I‖ ≠ 0 := by
    intro h0
    have := congrArg Complex.re (norm_eq_zero.mp h0)
    simp at this
    linarith [Real.cosh_pos v]
  have heq_norm : ‖(Real.cosh v : ℂ) - (Real.sinh v : ℂ) * I‖ =
      ‖(Real.cosh v : ℂ) + (Real.sinh v : ℂ) * I‖ := by
    have hsq : ‖(Real.cosh v : ℂ) - (Real.sinh v : ℂ) * I‖ ^ 2 =
        ‖(Real.cosh v : ℂ) + (Real.sinh v : ℂ) * I‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp
    nlinarith [norm_nonneg ((Real.cosh v : ℂ) - (Real.sinh v : ℂ) * I),
      norm_nonneg ((Real.cosh v : ℂ) + (Real.sinh v : ℂ) * I)]
  rw [heq_norm, div_self hne]

/-- Elementary bound `‖logDeriv riemannZeta (5/2 - iy)‖ ≤ 3` via `Λ(n) ≤ n` and `∑ n^{-3/2} ≤ 3`. -/
private lemma norm_logDeriv_riemannZeta_five_halves (y : ℝ) :
    ‖logDeriv riemannZeta ((5 / 2 : ℂ) - (y : ℂ) * I)‖ ≤ 3 := by
  have hre : 1 < ((5 / 2 : ℂ) - (y : ℂ) * I).re := by simp; norm_num
  have hL := LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
  have hSum := ArithmeticFunction.LSeriesSummable_vonMangoldt hre
  have heq : logDeriv riemannZeta ((5 / 2 : ℂ) - (y : ℂ) * I) =
      -LSeries (fun k => (Λ k : ℂ)) ((5 / 2 : ℂ) - (y : ℂ) * I) := by
    rw [hL, logDeriv_apply, neg_div, neg_neg]
  rw [heq, norm_neg, LSeries]
  -- Bound each term `‖LSeries.term Λ (5/2 - iy) n‖ ≤ (n : ℝ)^(-(3/2))`
  have hSum32 : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    simpa using (Real.summable_nat_rpow_inv (p := 3 / 2)).mpr (by norm_num)
  have hpt : ∀ n : ℕ, ‖LSeries.term (fun k => (Λ k : ℂ)) ((5 / 2 : ℂ) - (y : ℂ) * I) n‖ ≤
      (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro n
    by_cases h0 : n = 0
    · subst h0; simp [LSeries.term]
    · simp only [LSeries.term, h0, ↓reduceIte, norm_div]
      have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h0)]
      have hre2 : ((5 / 2 : ℂ) - (y : ℂ) * I).re = 5 / 2 := by simp
      rw [hre2]
      have hLam : Λ n ≤ (n : ℝ) :=
        vonMangoldt_le_log.trans ((Real.log_le_sub_one_of_pos hn).trans (by linarith))
      calc Λ n / (n : ℝ) ^ (5 / 2 : ℝ)
          ≤ (n : ℝ) / (n : ℝ) ^ (5 / 2 : ℝ) :=
            div_le_div_of_nonneg_right hLam (Real.rpow_nonneg hn.le _)
        _ = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hn.le]
            conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn]
            norm_num
  have htsum_le : ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 := by
    have htele : ∀ N : ℕ,
        ∑ n ∈ Finset.range (N + 2), (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 - 2 / Real.sqrt ((N + 1 : ℕ) : ℝ) := by
      intro N
      induction N with
      | zero =>
        simp only [zero_add, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
          Nat.cast_zero, Real.zero_rpow (by norm_num : -(3 / 2 : ℝ) ≠ 0), Nat.cast_one,
          Real.one_rpow, zero_add, Real.sqrt_one, div_one]
        norm_num
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hstep : ((k + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
            2 / Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 / Real.sqrt ((k + 2 : ℕ) : ℝ) := by
          set a : ℝ := Real.sqrt ((k + 1 : ℕ) : ℝ)
          set b : ℝ := Real.sqrt ((k + 2 : ℕ) : ℝ)
          have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
          have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
          have ha2 : a ^ 2 = ((k + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
          have hb2 : b ^ 2 = ((k + 2 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
          have hab_sq : b ^ 2 - a ^ 2 = 1 := by
            rw [ha2, hb2]; push_cast; ring
          have hab : a < b := by nlinarith
          have hrpow : ((k + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) = (b ^ 3)⁻¹ := by
            rw [← hb2, ← Real.rpow_natCast b 2, ← Real.rpow_mul hb_pos.le]
            norm_num
          rw [hrpow, inv_eq_one_div, div_sub_div _ _ ha_pos.ne' hb_pos.ne',
            div_le_div_iff₀ (by positivity) (by positivity)]
          have hprod : 2 * (b - a) * (b + a) = 2 := by nlinarith [hab_sq]
          have hkey : a * b * (b + a) ≤ 2 * b ^ 3 := by nlinarith [hab, hb_pos, ha_pos]
          nlinarith [hprod, hkey, mul_pos ha_pos hb_pos, pow_pos hb_pos 2]
        have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast]
        linarith
    refine le_of_tendsto (hSum32.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)) ?_
    filter_upwards with N
    have hle := htele N
    have hpos : 0 ≤ 2 / Real.sqrt ((N + 1 : ℕ) : ℝ) := by positivity
    dsimp only [Function.comp_apply]
    linarith
  calc ‖∑' n, LSeries.term (fun k => (Λ k : ℂ)) ((5 / 2 : ℂ) - (y : ℂ) * I) n‖
      ≤ ∑' n, ‖LSeries.term (fun k => (Λ k : ℂ)) ((5 / 2 : ℂ) - (y : ℂ) * I) n‖ :=
        norm_tsum_le_tsum_norm hSum.norm
    _ ≤ ∑' (n : ℕ), (n : ℝ) ^ (-(3 / 2 : ℝ)) := Summable.tsum_le_tsum hpt hSum.norm hSum32
    _ ≤ 3 := htsum_le

/-- Pointwise bound on the left vertical edge `Re(s) = -3/2`:
    `‖logDeriv riemannZeta (-3/2 + iy)‖ ≤ 14 + log (3 + |y|)` for all `y : ℝ`. -/
theorem norm_logDeriv_riemannZeta_neg_three_halves (y : ℝ) :
    ‖logDeriv riemannZeta (-(3 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ 14 + Real.log (3 + |y|) := by
  set s : ℂ := (5 / 2 : ℂ) - (y : ℂ) * I
  have h1s : 1 - s = -(3 / 2 : ℂ) + (y : ℂ) * I := by dsimp only [s]; ring
  have hs_int : ∀ n : ℤ, s ≠ (n : ℂ) := by
    intro n hn
    have hre := congrArg Complex.re hn
    simp only [s, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, Complex.intCast_re,
      show ((5 : ℂ) / 2).re = 5 / 2 by norm_num] at hre
    have h2 : (2 * n : ℤ) = 5 := by
      have : ((2 * n : ℤ) : ℝ) = (5 : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  have hs_re : 1 < s.re := by simp [s]; norm_num
  have hs_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs_re
  have hfe := logDeriv_riemannZeta_one_sub hs_int hs_ne
  have heq : logDeriv riemannZeta (1 - s) =
      -logDeriv riemannZeta s + Complex.log (2 * Real.pi) - Complex.digamma s +
        (Real.pi : ℂ) / 2 * Complex.tan ((Real.pi : ℂ) * s / 2) := by
    linear_combination hfe
  rw [← h1s, heq]
  have h1 : ‖-logDeriv riemannZeta s‖ ≤ 3 := by
    rw [norm_neg]; exact norm_logDeriv_riemannZeta_five_halves y
  have h2 : ‖Complex.log (2 * (Real.pi : ℂ))‖ ≤ 2 := by
    have h2pi : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [h2pi, ← Complex.ofReal_log (by positivity), Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))]
    rw [← Real.exp_le_exp, Real.exp_log (by positivity)]
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [hsq]
    nlinarith [Real.exp_one_gt_d9, Real.pi_lt_d4]
  have h3 : ‖Complex.digamma s‖ ≤ Real.log (3 + |y|) + (Real.pi + 3) := by
    have hs1 : 1 ≤ ‖s‖ := by
      have := Complex.abs_re_le_norm s
      have hsre : s.re = 5 / 2 := by simp [s]
      rw [hsre, abs_of_pos (by norm_num)] at this
      linarith
    have hdig := Complex.norm_digamma_le (by linarith : 0 < s.re) hs1
    have hsnorm : ‖s‖ ≤ 3 + |y| := by
      calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
        _ = 5 / 2 + |-y| := by simp [s, show ((5 : ℂ) / 2).re = 5 / 2 by norm_num,
            show ((5 : ℂ) / 2).im = 0 by norm_num, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)]
        _ ≤ 3 + |y| := by rw [abs_neg]; linarith
    have hlog : Real.log ‖s‖ ≤ Real.log (3 + |y|) := Real.log_le_log (by linarith) hsnorm
    linarith
  have h4 : ‖(Real.pi : ℂ) / 2 * Complex.tan ((Real.pi : ℂ) * s / 2)‖ = Real.pi / 2 := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      Complex.norm_ofNat, norm_tan_five_pi_div_four_sub y, mul_one]
  calc ‖-logDeriv riemannZeta s + Complex.log (2 * ↑Real.pi) - Complex.digamma s +
          ↑Real.pi / 2 * Complex.tan (↑Real.pi * s / 2)‖
      ≤ ‖-logDeriv riemannZeta s + Complex.log (2 * ↑Real.pi) - Complex.digamma s‖ +
          ‖↑Real.pi / 2 * Complex.tan (↑Real.pi * s / 2)‖ := norm_add_le _ _
    _ ≤ ‖-logDeriv riemannZeta s + Complex.log (2 * ↑Real.pi)‖ + ‖Complex.digamma s‖ +
          ‖↑Real.pi / 2 * Complex.tan (↑Real.pi * s / 2)‖ := by linarith [norm_sub_le (-logDeriv riemannZeta s + Complex.log (2 * ↑Real.pi)) (Complex.digamma s)]
    _ ≤ ‖-logDeriv riemannZeta s‖ + ‖Complex.log (2 * ↑Real.pi)‖ + ‖Complex.digamma s‖ +
          ‖↑Real.pi / 2 * Complex.tan (↑Real.pi * s / 2)‖ := by linarith [norm_add_le (-logDeriv riemannZeta s) (Complex.log (2 * ↑Real.pi))]
    _ ≤ 14 + Real.log (3 + |y|) := by linarith [Real.pi_lt_d4]

/-- Explicit closed-form left-edge constant on `Re(s) = -3/2` for `0 < δ ≤ 1 / 10`. -/
def leftEdgeConst (δ : ℝ) : ℝ :=
  let Y1 := 2 * Real.pi / δ
  (14 + Real.log (3 + Y1)) * Real.exp (3 * δ / 2) * Real.log (1 + Y1 / 2) +
    (2 * Real.pi * Real.exp (3 * δ / 2) / δ ^ 3) * (16 / (3 * Y1 ^ 3) + 1 / (2 * Y1 ^ 2))

lemma continuous_logDeriv_riemannZeta_neg_three_halves :
    Continuous (fun y : ℝ => logDeriv riemannZeta (-(3 / 2 : ℂ) + (y : ℂ) * I)) := by
  have hcont : ∀ y : ℝ, ContinuousAt (logDeriv riemannZeta) (-(3 / 2 : ℂ) + (y : ℂ) * I) := by
    intro y
    set z : ℂ := -(3 / 2 : ℂ) + (y : ℂ) * I
    have hz1 : z ≠ 1 := fun h => by have := congrArg Complex.re h; simp [z] at this; norm_num at this
    have hz_ne0 : riemannZeta z ≠ 0 := by
      have h1z : 1 - z = (5 / 2 : ℂ) - (y : ℂ) * I := by dsimp only [z]; ring
      have hfe := riemannZeta_one_sub (s := 1 - z)
        (fun n h => by
          have := congrArg Complex.re h; rw [h1z] at this; simp at this
          have h2 : (2 * -(n : ℤ)) = 5 := by
            have : ((2 * -(n : ℤ) : ℤ) : ℝ) = (5 : ℝ) := by push_cast; linarith
            exact_mod_cast this
          omega)
        (fun h => by have := congrArg Complex.re h; rw [h1z] at this; simp at this; norm_num at this)
      rw [sub_sub_cancel] at hfe
      rw [hfe]
      have h52_re : 1 < (1 - z).re := by rw [h1z]; simp; norm_num
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_) ?_)
        (riemannZeta_ne_zero_of_one_lt_re h52_re)
      · rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne')]
        exact Complex.exp_ne_zero _
      · exact Complex.Gamma_ne_zero_of_re_pos (by linarith)
      · intro hc
        obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hc
        have hre := congrArg Complex.re hk
        have h1z_re : (1 - z).re = 5 / 2 := by rw [h1z]; simp
        simp only [Complex.div_ofNat_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          h1z_re, mul_zero, sub_zero, Complex.add_re, Complex.intCast_re,
          show ((2 : ℂ)).re = 2 by norm_num, show ((2 : ℂ)).im = 0 by norm_num,
          show ((1 : ℂ)).re = 1 by norm_num] at hre
        have h4k : (4 * k : ℤ) = 3 := by
          have : ((4 * k : ℤ) : ℝ) = 3 := by
            push_cast
            nlinarith [Real.pi_pos]
          exact_mod_cast this
        omega
    have hAn : AnalyticAt ℂ riemannZeta z := by
      have hOpen : DifferentiableOn ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
        fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
      exact hOpen.analyticAt (isOpen_compl_singleton.mem_nhds hz1)
    exact (hAn.deriv.div hAn hz_ne0).continuousAt
  refine continuous_iff_continuousAt.mpr fun y =>
    ContinuousAt.comp (f := fun w : ℝ => -(3 / 2 : ℂ) + (w : ℂ) * I) (g := logDeriv riemannZeta)
      (hcont y) (by fun_prop : Continuous fun w : ℝ => -(3 / 2 : ℂ) + (w : ℂ) * I).continuousAt

/-- Integrability and explicit closed-form bound on the `Re(s) = -3/2` left vertical edge. -/
theorem integrable_and_norm_left_edge_le {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 10) (t : ℝ) :
    Integrable (fun y : ℝ => (-logDeriv riemannZeta (-(3 / 2 : ℂ) + (y : ℂ) * I)) *
        Complex.exp ((-(3 / 2 : ℂ) + (y : ℂ) * I) * (t : ℂ)) *
        hannHat δ (-(3 / 2 : ℂ) + (y : ℂ) * I) / (-(3 / 2 : ℂ) + (y : ℂ) * I)) ∧
    ‖(∫ y : ℝ, (-logDeriv riemannZeta (-(3 / 2 : ℂ) + (y : ℂ) * I)) *
        Complex.exp ((-(3 / 2 : ℂ) + (y : ℂ) * I) * (t : ℂ)) *
        hannHat δ (-(3 / 2 : ℂ) + (y : ℂ) * I) / (-(3 / 2 : ℂ) + (y : ℂ) * I)) /
        (2 * (Real.pi : ℂ))‖ ≤
      Real.exp (-(3 / 2 : ℝ) * t) * leftEdgeConst δ := by
  set Y1 : ℝ := 2 * Real.pi / δ with hY1_def
  have hY1_pos : 0 < Y1 := by positivity
  have hY1_ge60 : 60 ≤ Y1 := by
    rw [hY1_def, le_div_iff₀ hδ]
    nlinarith [Real.pi_gt_three]
  set E : ℝ := Real.exp (3 * δ / 2)
  have hE_pos : 0 < E := Real.exp_pos _
  -- Pointwise majorant `M(y)` split at `|y| ≤ Y1` vs `|y| > Y1`
  let M_in : ℝ → ℝ := fun y =>
    if |y| ≤ Y1 then (14 + Real.log (3 + Y1)) * E * (2 / (2 + |y|)) else 0
  let M_out : ℝ → ℝ := fun y =>
    if Y1 < |y| then (2 * Real.pi ^ 2 * E / δ ^ 3) * (16 / |y| ^ 4 + 1 / |y| ^ 3) else 0
  have hInt_in : Integrable M_in := by
    have hcont : ContinuousOn (fun y : ℝ => (14 + Real.log (3 + Y1)) * E * (2 / (2 + |y|)))
        (Set.Icc (-Y1) Y1) := by
      refine Continuous.continuousOn ?_
      refine continuous_const.mul (continuous_const.div (by fun_prop) fun y => by positivity)
    have hintIcc := hcont.integrableOn_Icc (μ := volume)
    have heq : M_in = Set.indicator (Set.Icc (-Y1) Y1)
        (fun y : ℝ => (14 + Real.log (3 + Y1)) * E * (2 / (2 + |y|))) := by
      ext y; simp [M_in, Set.indicator, Set.mem_Icc, abs_le]
    rw [heq]
    exact hintIcc.integrable_indicator measurableSet_Icc
  have hpre_Ioi : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi Y1 = Set.Iio (-Y1) := by
    ext x; simp [lt_neg]
  have hInt_out : Integrable M_out := by
    have h1 : IntegrableOn (fun y : ℝ => y ^ (-4 : ℝ)) (Set.Ioi Y1) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hY1_pos
    have h2 : IntegrableOn (fun y : ℝ => y ^ (-3 : ℝ)) (Set.Ioi Y1) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hY1_pos
    have hpos_int : IntegrableOn (fun y : ℝ => (2 * Real.pi ^ 2 * E / δ ^ 3) * (16 / y ^ 4 + 1 / y ^ 3))
        (Set.Ioi Y1) volume := by
      have hcomb : IntegrableOn (fun y : ℝ => (2 * Real.pi ^ 2 * E / δ ^ 3) * (16 * y ^ (-4 : ℝ) + 1 * y ^ (-3 : ℝ)))
          (Set.Ioi Y1) volume := ((h1.const_mul 16).add (h2.const_mul 1)).const_mul (2 * Real.pi ^ 2 * E / δ ^ 3)
      refine hcomb.congr_fun (fun y hy => ?_) measurableSet_Ioi
      have hy0 : 0 < y := lt_trans hY1_pos hy
      simp only [one_mul, one_div]
      rw [Real.rpow_neg hy0.le, Real.rpow_neg hy0.le, div_eq_mul_inv]
      norm_cast
    have hneg_int : IntegrableOn (fun y : ℝ => (2 * Real.pi ^ 2 * E / δ ^ 3) * (16 / (-y) ^ 4 + 1 / (-y) ^ 3))
        (Set.Iio (-Y1)) volume := by
      have hcomp := hpos_int.comp_neg
      simpa [hpre_Ioi] using hcomp
    have heq : M_out =
        Set.indicator (Set.Ioi Y1) (fun y : ℝ => (2 * Real.pi ^ 2 * E / δ ^ 3) * (16 / y ^ 4 + 1 / y ^ 3)) +
        Set.indicator (Set.Iio (-Y1)) (fun y : ℝ => (2 * Real.pi ^ 2 * E / δ ^ 3) * (16 / (-y) ^ 4 + 1 / (-y) ^ 3)) := by
      ext y
      simp only [M_out, Pi.add_apply, Set.indicator, Set.mem_Ioi, Set.mem_Iio]
      by_cases hp : Y1 < y
      · have hnot : ¬ y < -Y1 := by linarith
        have hyp : 0 < y := lt_trans hY1_pos hp
        simp [hp, hnot, abs_of_pos hyp]
      · by_cases hn : y < -Y1
        · have hyn : y < 0 := by linarith
          have hny : Y1 < -y := by linarith
          simp [hp, hn, abs_of_neg hyn, hny]
        · have habs : ¬ Y1 < |y| := by
            push Not at hp hn ⊢
            exact abs_le.mpr ⟨by linarith, hp⟩
          simp [hp, hn, habs]
    rw [heq]
    exact (hpos_int.integrable_indicator measurableSet_Ioi).add
      (hneg_int.integrable_indicator measurableSet_Iio)
  -- Pointwise norm bound on integrand
  have hne : ∀ y : ℝ, -(3 / 2 : ℂ) + (y : ℂ) * I ≠ 0 := fun y h => by
    have := congrArg Complex.re h; simp at this
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ => (-logDeriv riemannZeta (-(3 / 2 : ℂ) + (y : ℂ) * I)) *
        Complex.exp ((-(3 / 2 : ℂ) + (y : ℂ) * I) * (t : ℂ)) *
        hannHat δ (-(3 / 2 : ℂ) + (y : ℂ) * I) / (-(3 / 2 : ℂ) + (y : ℂ) * I)) volume := by
    have hc1 := continuous_logDeriv_riemannZeta_neg_three_halves.neg
    have hc2 : Continuous (fun y : ℝ => Complex.exp ((-(3 / 2 : ℂ) + (y : ℂ) * I) * (t : ℂ))) := by fun_prop
    have hc3 : Continuous (fun y : ℝ => hannHat δ (-(3 / 2 : ℂ) + (y : ℂ) * I)) :=
      (differentiable_hannHat hδ).continuous.comp (by fun_prop)
    exact (((hc1.mul hc2).mul hc3).div (by fun_prop) hne).aestronglyMeasurable
  have hpt : ∀ y : ℝ,
      ‖(-logDeriv riemannZeta (-(3 / 2 : ℂ) + (y : ℂ) * I)) *
          Complex.exp ((-(3 / 2 : ℂ) + (y : ℂ) * I) * (t : ℂ)) *
          hannHat δ (-(3 / 2 : ℂ) + (y : ℂ) * I) / (-(3 / 2 : ℂ) + (y : ℂ) * I)‖ ≤
        Real.exp (-(3 / 2 : ℝ) * t) * (M_in y + M_out y) := by
    intro y
    set z : ℂ := -(3 / 2 : ℂ) + (y : ℂ) * I
    have hz_re : z.re = -(3 / 2 : ℝ) := by simp [z]
    have hz_im : z.im = y := by simp [z]
    have hz_abs_re : |z.re| = 3 / 2 := by rw [hz_re, abs_neg, abs_of_pos (by norm_num)]
    have hexp : ‖Complex.exp (z * (t : ℂ))‖ = Real.exp (-(3 / 2 : ℝ) * t) := by
      rw [Complex.norm_exp]; congr 1; simp [hz_re]
    rw [norm_div, norm_mul, norm_mul, norm_neg, hexp]
    have hlog := norm_logDeriv_riemannZeta_neg_three_halves y
    by_cases hy : |y| ≤ Y1
    · have hM : M_in y + M_out y = (14 + Real.log (3 + Y1)) * E * (2 / (2 + |y|)) := by
        simp [M_in, M_out, hy, not_lt.mpr hy]
      rw [hM]
      have hhat : ‖hannHat δ z‖ ≤ E := by
        have h1 := norm_hannHat_le hδ z
        rw [hz_abs_re] at h1
        have harg : δ * (3 / 2) = 3 * δ / 2 := by ring
        rwa [harg] at h1
      have hlogY : 14 + Real.log (3 + |y|) ≤ 14 + Real.log (3 + Y1) := by
        linarith [Real.log_le_log (by positivity : (0 : ℝ) < 3 + |y|) (by linarith : 3 + |y| ≤ 3 + Y1)]
      have hinvz : 1 / ‖z‖ ≤ 2 / (2 + |y|) := by
        rw [div_le_div_iff₀ (norm_pos_iff.mpr (hne y)) (by positivity)]
        have hsq : (2 + |y|) ^ 2 ≤ (2 * ‖z‖) ^ 2 := by
          rw [mul_pow, Complex.sq_norm, Complex.normSq_apply, hz_re, hz_im]
          have : y * y = |y| ^ 2 := by rw [sq_abs, sq]
          nlinarith [abs_nonneg y]
        nlinarith [norm_nonneg z, abs_nonneg y]
      have hprod : ‖logDeriv riemannZeta z‖ * Real.exp (-(3 / 2 : ℝ) * t) * ‖hannHat δ z‖ / ‖z‖ =
          Real.exp (-(3 / 2 : ℝ) * t) * (‖logDeriv riemannZeta z‖ * ‖hannHat δ z‖ * (1 / ‖z‖)) := by ring
      rw [hprod]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      have h12 : ‖logDeriv riemannZeta z‖ * ‖hannHat δ z‖ ≤ (14 + Real.log (3 + Y1)) * E :=
        mul_le_mul (hlog.trans hlogY) hhat (norm_nonneg _) (by positivity [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 3 + Y1)])
      exact mul_le_mul h12 hinvz (by positivity) (by positivity [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 3 + Y1)])
    · push Not at hy
      have hM : M_in y + M_out y = (2 * Real.pi ^ 2 * E / δ ^ 3) * (16 / |y| ^ 4 + 1 / |y| ^ 3) := by
        simp [M_in, M_out, hy, not_le.mpr hy]
      rw [hM]
      have hy_pos : 0 < |y| := lt_trans hY1_pos hy
      have hdy : 2 * Real.pi < δ * |y| := by
        rw [hY1_def, div_lt_iff₀ hδ] at hy; linarith
      have hdy2 : 4 * Real.pi ^ 2 < δ ^ 2 * y ^ 2 := by
        nlinarith [sq_abs y, Real.pi_pos, hδ, hy_pos]
      have hgap_half : (1 / 2 : ℝ) * δ ^ 2 * y ^ 2 ≤ δ ^ 2 * y ^ 2 - δ ^ 2 * (-(3 / 2 : ℝ)) ^ 2 - Real.pi ^ 2 := by
        have hsmall : δ ^ 2 * (9 / 4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
        nlinarith [hdy2, hsmall]
      have him : Real.pi ^ 2 + δ ^ 2 * z.re ^ 2 < δ ^ 2 * z.im ^ 2 := by
        rw [hz_re, hz_im]
        have : 0 < δ ^ 2 * y ^ 2 := by nlinarith [Real.pi_pos, hdy2]
        linarith
      have hdec := norm_hannHat_decay hδ him
      rw [hz_re, hz_im, abs_neg, abs_of_pos (by norm_num)] at hdec
      have hhat_out : ‖hannHat δ z‖ ≤ 2 * Real.pi ^ 2 * E / (δ ^ 3 * |y| ^ 3) := by
        have hEeq : Real.exp (δ * (3 / 2)) = E := by dsimp only [E]; congr 1; ring
        rw [hEeq] at hdec
        have hy2_pos : 0 < y ^ 2 := by nlinarith [sq_abs y]
        have hden_ge : δ * |y| * ((1 / 2 : ℝ) * δ ^ 2 * y ^ 2) ≤
            δ * |y| * (δ ^ 2 * y ^ 2 - δ ^ 2 * (-(3 / 2 : ℝ)) ^ 2 - Real.pi ^ 2) :=
          mul_le_mul_of_nonneg_left hgap_half (by positivity)
        have h1 := hdec.trans (div_le_div_of_nonneg_left (by positivity)
          (by positivity) hden_ge)
        have heq_den : Real.pi ^ 2 * E / (δ * |y| * (1 / 2 * δ ^ 2 * y ^ 2)) =
            2 * Real.pi ^ 2 * E / (δ ^ 3 * |y| ^ 3) := by
          have hy2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
          rw [hy2]; field_simp [hδ.ne', hy_pos.ne']
        rwa [heq_den] at h1
      have hlog_lin : 14 + Real.log (3 + |y|) ≤ 16 + |y| := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 3 + |y|)]
      have hinvz : 1 / ‖z‖ ≤ 1 / |y| := by
        refine one_div_le_one_div_of_le hy_pos ?_
        simpa [hz_im] using Complex.abs_im_le_norm z
      have hprod : ‖logDeriv riemannZeta z‖ * Real.exp (-(3 / 2 : ℝ) * t) * ‖hannHat δ z‖ / ‖z‖ =
          Real.exp (-(3 / 2 : ℝ) * t) * (‖logDeriv riemannZeta z‖ * ‖hannHat δ z‖ * (1 / ‖z‖)) := by ring
      rw [hprod]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      have h12 : ‖logDeriv riemannZeta z‖ * ‖hannHat δ z‖ ≤
          (16 + |y|) * (2 * Real.pi ^ 2 * E / (δ ^ 3 * |y| ^ 3)) :=
        mul_le_mul (hlog.trans hlog_lin) hhat_out (norm_nonneg _) (by positivity)
      have h123 := mul_le_mul h12 hinvz (by positivity) (by positivity)
      refine h123.trans_eq ?_
      field_simp [hδ.ne', hy_pos.ne']
  have hInt : Integrable (fun y : ℝ => (-logDeriv riemannZeta (-(3 / 2 : ℂ) + (y : ℂ) * I)) *
        Complex.exp ((-(3 / 2 : ℂ) + (y : ℂ) * I) * (t : ℂ)) *
        hannHat δ (-(3 / 2 : ℂ) + (y : ℂ) * I) / (-(3 / 2 : ℂ) + (y : ℂ) * I)) :=
    ((hInt_in.add hInt_out).const_mul (Real.exp (-(3 / 2 : ℝ) * t))).mono' hmeas (Eventually.of_forall hpt)
  -- Evaluate `∫ M_in` and `∫ M_out`
  have hEval_in : ∫ y : ℝ, M_in y =
      (14 + Real.log (3 + Y1)) * E * (4 * Real.log (1 + Y1 / 2)) := by
    let g_in : ℝ → ℝ := fun y => (14 + Real.log (3 + Y1)) * E * (2 / (2 + |y|))
    have hEq_ind : M_in = Set.indicator (Set.Icc (-Y1) Y1) g_in := by
      ext y; simp [M_in, g_in, Set.indicator, Set.mem_Icc, abs_le]
    rw [hEq_ind, MeasureTheory.integral_indicator measurableSet_Icc,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -Y1 ≤ Y1)]
    dsimp only [g_in]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hc_abs : Continuous (fun y : ℝ => 2 / (2 + |y|)) :=
      continuous_const.div (by fun_prop) fun y => by positivity
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc_abs.intervalIntegrable (-Y1) 0) (hc_abs.intervalIntegrable 0 Y1)]
    have hNeg : ∫ y in (-Y1)..(0 : ℝ), 2 / (2 + |y|) = ∫ y in (0 : ℝ)..Y1, 2 / (2 + |y|) := by
      have hcomp := intervalIntegral.integral_comp_neg (f := fun y : ℝ => 2 / (2 + |y|)) (a := 0) (b := Y1)
      simpa only [neg_zero, abs_neg] using hcomp.symm
    rw [hNeg]
    have hPos : ∫ y in (0 : ℝ)..Y1, 2 / (2 + |y|) = 2 * Real.log (1 + Y1 / 2) := by
      have hEqPos : ∀ y ∈ Set.uIcc (0 : ℝ) Y1, 2 / (2 + |y|) = 2 / (2 + y) := by
        intro y hy
        rw [Set.uIcc_of_le hY1_pos.le] at hy
        rw [abs_of_nonneg hy.1]
      rw [intervalIntegral.integral_congr hEqPos]
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ => 2 * Real.log (2 + y)) (f' := fun y : ℝ => 2 / (2 + y))
        (a := 0) (b := Y1)
        (fun y hy => by
          rw [Set.uIcc_of_le hY1_pos.le] at hy
          have hpos : 2 + y ≠ 0 := by linarith [hy.1]
          have h1 : HasDerivAt (fun x : ℝ => 2 + x) 1 y := by simpa using (hasDerivAt_id y).const_add (2 : ℝ)
          have h2 := (h1.log hpos).const_mul (2 : ℝ)
          convert h2 using 1; ring)
        ((continuousOn_const.div (continuousOn_const.add continuousOn_id) fun y hy => by
          simp only [Pi.add_apply, id_eq]; linarith [hy.1]).intervalIntegrable_of_Icc hY1_pos.le)
      rw [hFTC, add_zero, ← mul_sub, ← Real.log_div (by linarith) (by norm_num)]
      congr 2; ring
    rw [hPos]; ring
  have hEval_out : ∫ y : ℝ, M_out y =
      (2 * Real.pi ^ 2 * E / δ ^ 3) * (2 * (16 / (3 * Y1 ^ 3) + 1 / (2 * Y1 ^ 2))) := by
    let f_out : ℝ → ℝ := fun y => (2 * Real.pi ^ 2 * E / δ ^ 3) * (16 / y ^ 4 + 1 / y ^ 3)
    have h1 : IntegrableOn (fun y : ℝ => y ^ (-4 : ℝ)) (Set.Ioi Y1) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hY1_pos
    have h2 : IntegrableOn (fun y : ℝ => y ^ (-3 : ℝ)) (Set.Ioi Y1) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hY1_pos
    have hpos_int : IntegrableOn f_out (Set.Ioi Y1) volume := by
      have hcomb : IntegrableOn (fun y : ℝ => (2 * Real.pi ^ 2 * E / δ ^ 3) * (16 * y ^ (-4 : ℝ) + 1 * y ^ (-3 : ℝ)))
          (Set.Ioi Y1) volume := ((h1.const_mul 16).add (h2.const_mul 1)).const_mul (2 * Real.pi ^ 2 * E / δ ^ 3)
      refine hcomb.congr_fun (fun y hy => ?_) measurableSet_Ioi
      have hy0 : 0 < y := lt_trans hY1_pos hy
      simp only [f_out, one_mul, one_div]
      rw [Real.rpow_neg hy0.le, Real.rpow_neg hy0.le, div_eq_mul_inv]
      norm_cast
    have hneg_int : IntegrableOn (fun y => f_out (-y)) (Set.Iio (-Y1)) volume := by
      simpa [hpre_Ioi] using hpos_int.comp_neg
    have heq : M_out =
        fun y => Set.indicator (Set.Ioi Y1) f_out y + Set.indicator (Set.Iio (-Y1)) (fun z => f_out (-z)) y := by
      ext y
      simp only [M_out, f_out, Set.indicator, Set.mem_Ioi, Set.mem_Iio]
      by_cases hp : Y1 < y
      · have hnot : ¬ y < -Y1 := by linarith
        have hyp : 0 < y := lt_trans hY1_pos hp
        simp [hp, hnot, abs_of_pos hyp]
      · by_cases hn : y < -Y1
        · have hyn : y < 0 := by linarith
          have hny : Y1 < -y := by linarith
          simp [hp, hn, abs_of_neg hyn, hny]
        · have habs : ¬ Y1 < |y| := by
            push Not at hp hn ⊢
            exact abs_le.mpr ⟨by linarith, hp⟩
          simp [hp, hn, habs]
    rw [heq, MeasureTheory.integral_add (hpos_int.integrable_indicator measurableSet_Ioi)
      (hneg_int.integrable_indicator measurableSet_Iio),
      MeasureTheory.integral_indicator measurableSet_Ioi,
      MeasureTheory.integral_indicator measurableSet_Iio]
    have hNegEq : ∫ y in Set.Iio (-Y1), f_out (-y) = ∫ y in Set.Ioi Y1, f_out y := by
      rw [← MeasureTheory.integral_indicator measurableSet_Iio,
        ← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_neg_eq_self (f := Set.indicator (Set.Ioi Y1) f_out)]
      congr 1; ext y
      simp only [Set.indicator, Set.mem_Iio, Set.mem_Ioi, lt_neg]
    rw [hNegEq]
    have hPosEval : ∫ y in Set.Ioi Y1, f_out y =
        (2 * Real.pi ^ 2 * E / δ ^ 3) * (16 / (3 * Y1 ^ 3) + 1 / (2 * Y1 ^ 2)) := by
      have hcongr : ∫ y in Set.Ioi Y1, f_out y =
          (2 * Real.pi ^ 2 * E / δ ^ 3) *
            ((16 * ∫ y in Set.Ioi Y1, y ^ (-4 : ℝ)) + ∫ y in Set.Ioi Y1, y ^ (-3 : ℝ)) := by
        rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_add (h1.const_mul 16) h2,
          ← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
        have hy0 : 0 < y := lt_trans hY1_pos hy
        simp only [f_out, one_div]
        rw [Real.rpow_neg hy0.le, Real.rpow_neg hy0.le, div_eq_mul_inv]
        norm_cast
      rw [hcongr, integral_Ioi_rpow_of_lt (by norm_num) hY1_pos,
        integral_Ioi_rpow_of_lt (by norm_num) hY1_pos]
      norm_num
      field_simp [hY1_pos.ne']
      exact Or.inl trivial
    rw [hPosEval]; ring
  refine ⟨hInt, ?_⟩
  rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  calc ‖∫ y : ℝ, (-logDeriv riemannZeta (-(3 / 2 : ℂ) + (y : ℂ) * I)) *
          Complex.exp ((-(3 / 2 : ℂ) + (y : ℂ) * I) * (t : ℂ)) *
          hannHat δ (-(3 / 2 : ℂ) + (y : ℂ) * I) / (-(3 / 2 : ℂ) + (y : ℂ) * I)‖ / (2 * Real.pi)
      ≤ (∫ y : ℝ, Real.exp (-(3 / 2 : ℝ) * t) * (M_in y + M_out y)) / (2 * Real.pi) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact (MeasureTheory.norm_integral_le_integral_norm _).trans
          (MeasureTheory.integral_mono hInt.norm ((hInt_in.add hInt_out).const_mul _) hpt)
    _ = Real.exp (-(3 / 2 : ℝ) * t) * ((∫ y : ℝ, M_in y) + (∫ y : ℝ, M_out y)) / (2 * Real.pi) := by
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hInt_in hInt_out]
    _ ≤ Real.exp (-(3 / 2 : ℝ) * t) * leftEdgeConst δ := by
        rw [hEval_in, hEval_out, leftEdgeConst]
        have h4div : 4 / (2 * Real.pi) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
        have hlog1 : 0 ≤ Real.log (1 + Y1 / 2) := Real.log_nonneg (by linarith)
        have hlog3 : 0 ≤ 14 + Real.log (3 + Y1) := by
          linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 3 + Y1)]
        have hterm1 : (14 + Real.log (3 + Y1)) * E * (4 * Real.log (1 + Y1 / 2)) / (2 * Real.pi) ≤
            (14 + Real.log (3 + Y1)) * E * Real.log (1 + Y1 / 2) := by
          have : (14 + Real.log (3 + Y1)) * E * (4 * Real.log (1 + Y1 / 2)) / (2 * Real.pi) =
              ((14 + Real.log (3 + Y1)) * E * Real.log (1 + Y1 / 2)) * (4 / (2 * Real.pi)) := by ring
          rw [this]
          exact mul_le_of_le_one_right (by positivity) h4div
        have hterm2 : (2 * Real.pi ^ 2 * E / δ ^ 3) * (2 * (16 / (3 * Y1 ^ 3) + 1 / (2 * Y1 ^ 2))) /
            (2 * Real.pi) =
            (2 * Real.pi * E / δ ^ 3) * (16 / (3 * Y1 ^ 3) + 1 / (2 * Y1 ^ 2)) := by
          field_simp [Real.pi_ne_zero, hδ.ne']
        rw [mul_div_assoc, add_div, hterm2]
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)

/-! ### 5. Zero-Free Horizontal Edges `H_k ∈ [k, k + 1]` and Vanishing Limit -/

/-- Elementary bound `‖Complex.tan z‖ ≤ 2` whenever `1 ≤ |z.im|`. -/
lemma norm_tan_le_two_of_one_le_abs_im {z : ℂ} (hz : 1 ≤ |z.im|) :
    ‖Complex.tan z‖ ≤ 2 := by
  rw [Complex.tan_eq_sin_div_cos, Complex.sin, Complex.cos, norm_div]
  have he1 : ‖Complex.exp (-(z * I))‖ = Real.exp z.im := by
    rw [Complex.norm_exp]; simp
  have he2 : ‖Complex.exp (z * I)‖ = Real.exp (-z.im) := by
    rw [Complex.norm_exp]; simp
  have hnum : ‖(Complex.exp (-(z * I)) - Complex.exp (z * I)) * I / 2‖ ≤
      (Real.exp |z.im| + Real.exp (-|z.im|)) / 2 := by
    rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    refine (norm_sub_le _ _).trans ?_
    rw [he1, he2]
    rcases le_or_gt 0 z.im with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, neg_neg, add_comm]
  have hden : (Real.exp |z.im| - Real.exp (-|z.im|)) / 2 ≤
      ‖(Complex.exp (z * I) + Complex.exp (-(z * I))) / 2‖ := by
    rw [norm_div, Complex.norm_ofNat]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    rcases le_or_gt 0 z.im with h | h
    · rw [abs_of_nonneg h]
      calc Real.exp z.im - Real.exp (-z.im)
          = ‖Complex.exp (-(z * I))‖ - ‖Complex.exp (z * I)‖ := by rw [he1, he2]
        _ ≤ ‖Complex.exp (-(z * I)) + Complex.exp (z * I)‖ := by
            have := norm_sub_norm_le (Complex.exp (-(z * I))) (-Complex.exp (z * I))
            simpa [sub_neg_eq_add, norm_neg] using this
        _ = ‖Complex.exp (z * I) + Complex.exp (-(z * I))‖ := by rw [add_comm]
    · rw [abs_of_neg h, neg_neg]
      calc Real.exp (-z.im) - Real.exp z.im
          = ‖Complex.exp (z * I)‖ - ‖Complex.exp (-(z * I))‖ := by rw [he1, he2]
        _ ≤ ‖Complex.exp (z * I) + Complex.exp (-(z * I))‖ := by
            have := norm_sub_norm_le (Complex.exp (z * I)) (-Complex.exp (-(z * I)))
            simpa [sub_neg_eq_add, norm_neg] using this
  have hexp_ge : 3 * Real.exp (-|z.im|) ≤ Real.exp |z.im| := by
    have h1 : (3 : ℝ) ≤ Real.exp (2 * |z.im|) := by
      calc (3 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith [Real.exp_one_gt_d9]
        _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
        _ ≤ Real.exp (2 * |z.im|) := Real.exp_le_exp.mpr (by linarith)
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-|z.im|))
    rw [← Real.exp_add] at hmul
    simpa [show 2 * |z.im| + -|z.im| = |z.im| by ring] using hmul
  have hden_pos : 0 < (Real.exp |z.im| - Real.exp (-|z.im|)) / 2 := by
    linarith [Real.exp_pos (-|z.im|)]
  rw [neg_mul]
  calc ‖(Complex.exp (-(z * I)) - Complex.exp (z * I)) * I / 2‖ /
          ‖(Complex.exp (z * I) + Complex.exp (-(z * I))) / 2‖
      ≤ ((Real.exp |z.im| + Real.exp (-|z.im|)) / 2) /
          ((Real.exp |z.im| - Real.exp (-|z.im|)) / 2) :=
        div_le_div₀ (by positivity) hnum hden_pos hden
    _ ≤ 2 := by
        rw [div_le_iff₀ hden_pos]
        linarith

/-- Horizontal-line bound for `‖logDeriv riemannZeta (x + y * I)‖` when `|y| = H ≥ 20` avoids
    all `|(ρᵢ).im|` with `‖ρᵢ‖ ≤ 2(H + 3)` by at least `δH ∈ (0, 1]`. -/
private lemma norm_logDeriv_riemannZeta_horizontal_le
    {H δH Cn : ℝ} (hH : 20 ≤ H) (hδH_pos : 0 < δH) (_hδH_le : δH ≤ 1)
    (_hCn_pos : 0 < Cn)
    (hCn : ({i : RiemannXiZerosIndex | ‖riemannXiZeros i‖ ≤ 2 * (H + 3)}.ncard : ℝ) ≤
      Cn * (2 * (H + 3) * Real.log (2 * (H + 3))))
    (havoid : ∀ i : RiemannXiZerosIndex, ‖riemannXiZeros i‖ ≤ 2 * (H + 3) →
      δH ≤ abs (H - |(riemannXiZeros i).im|))
    {x y : ℝ} (hx : x ∈ Set.Icc (-(3 / 2 : ℝ)) 2) (hy : |y| = H) :
    (∀ i : RiemannXiZerosIndex, (x : ℂ) + (y : ℂ) * I ≠ riemannXiZeros i) ∧
    ‖logDeriv riemannZeta ((x : ℂ) + (y : ℂ) * I)‖ ≤
      (‖logDeriv riemannXi 0‖ + 22) +
        (Cn * (2 * (H + 3) * Real.log (2 * (H + 3)))) * (1 / δH + 2) +
        2 * (H + 3) * (∑' i : RiemannXiZerosIndex, ‖(riemannXiZeros i)⁻¹‖ ^ 2) +
        2 * Real.log (H + 3) := by
  -- Helper: bound for ANY `w = u + v * I` with `u ∈ [1/2, 5/2]` and `|v| = H`!
  have hHalf : ∀ (u v : ℝ), u ∈ Set.Icc (1 / 2 : ℝ) (5 / 2) → |v| = H →
      (∀ i : RiemannXiZerosIndex, (u : ℂ) + (v : ℂ) * I ≠ riemannXiZeros i) ∧
      ‖logDeriv riemannZeta ((u : ℂ) + (v : ℂ) * I)‖ ≤
        (‖logDeriv riemannXi 0‖ + 8) +
          (Cn * (2 * (H + 3) * Real.log (2 * (H + 3)))) * (1 / δH + 2) +
          2 * (H + 3) * (∑' i : RiemannXiZerosIndex, ‖(riemannXiZeros i)⁻¹‖ ^ 2) +
          1 / 2 * Real.log (H + 3) := by
    intro u v hu hv
    set w : ℂ := (u : ℂ) + (v : ℂ) * I
    have hw_re : w.re = u := by simp [w]
    have hw_im : w.im = v := by simp [w]
    have hw_norm_le : ‖w‖ ≤ H + 3 := by
      calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
        _ = |u| + H := by rw [hw_re, hw_im, hv]
        _ ≤ 5 / 2 + H := by rw [abs_of_pos (by linarith [hu.1])]; linarith [hu.2]
        _ ≤ H + 3 := by linarith
    have hw_norm_ge : H ≤ ‖w‖ := by
      simpa [hw_im, hv] using Complex.abs_im_le_norm w
    have hne : ∀ i : RiemannXiZerosIndex, w ≠ riemannXiZeros i := by
      intro i heq
      have hnorm : ‖riemannXiZeros i‖ ≤ 2 * (H + 3) := by
        rw [← heq]; linarith
      have hd := havoid i hnorm
      have him_eq : |(riemannXiZeros i).im| = H := by
        rw [← heq, hw_im, hv]
      rw [him_eq, sub_self, abs_zero] at hd
      linarith
    refine ⟨hne, ?_⟩
    have hw1 : w ≠ 1 := fun h => by
      have := congrArg Complex.im h; simp [w] at this; rw [this, abs_zero] at hv; linarith
    rw [logDeriv_riemannZeta_eq (by rw [hw_re]; linarith [hu.1]) hw1 hne]
    -- Bound the partial-fraction sum `∑' i, (1/(w - ρᵢ) + 1/ρᵢ)` by splitting at `‖ρᵢ‖ ≤ 2(H+3)`
    set near : Set RiemannXiZerosIndex := {i | ‖riemannXiZeros i‖ ≤ 2 * (H + 3)}
    have hnear_fin : near.Finite := finite_setOf_norm_riemannXiZeros_le (2 * (H + 3))
    set F_near : Finset RiemannXiZerosIndex := hnear_fin.toFinset
    have hS_norm : ‖∑' i : RiemannXiZerosIndex, (1 / (w - riemannXiZeros i) + 1 / riemannXiZeros i)‖ ≤
        (Cn * (2 * (H + 3) * Real.log (2 * (H + 3)))) * (1 / δH + 2) +
          2 * (H + 3) * (∑' i : RiemannXiZerosIndex, ‖(riemannXiZeros i)⁻¹‖ ^ 2) := by
      have hsum_pf := (summable_partial_fraction hne).norm
      have hsplit : ∑' i : RiemannXiZerosIndex, ‖1 / (w - riemannXiZeros i) + 1 / riemannXiZeros i‖ =
          (∑ i ∈ F_near, ‖1 / (w - riemannXiZeros i) + 1 / riemannXiZeros i‖) +
          ∑' i : RiemannXiZerosIndex,
            if i ∈ F_near then (0 : ℝ) else ‖1 / (w - riemannXiZeros i) + 1 / riemannXiZeros i‖ := by
        have h1 : Summable (fun i => if i ∈ F_near then ‖1 / (w - riemannXiZeros i) + 1 / riemannXiZeros i‖ else 0) :=
          summable_of_ne_finset_zero (s := F_near) fun i hi => by simp [hi]
        have h2 : Summable (fun i => if i ∈ F_near then (0 : ℝ) else ‖1 / (w - riemannXiZeros i) + 1 / riemannXiZeros i‖) :=
          hsum_pf.of_nonneg_of_le (fun i => by split_ifs <;> positivity) (fun i => by split_ifs <;> simp)
        have hadd := h1.tsum_add h2
        have hEq1 : ∑' i, (if i ∈ F_near then ‖1 / (w - riemannXiZeros i) + 1 / riemannXiZeros i‖ else 0) =
            ∑ i ∈ F_near, ‖1 / (w - riemannXiZeros i) + 1 / riemannXiZeros i‖ := by
          rw [tsum_eq_sum (s := F_near) fun i hi => by simp [hi]]
          exact Finset.sum_congr rfl fun i hi => by simp [hi]
        rw [← hEq1, ← hadd]
        congr 1; ext i; split_ifs <;> simp
      have hNearBound : ∑ i ∈ F_near, ‖1 / (w - riemannXiZeros i) + 1 / riemannXiZeros i‖ ≤
          (Cn * (2 * (H + 3) * Real.log (2 * (H + 3)))) * (1 / δH + 2) := by
        have hcard : (F_near.card : ℝ) ≤ Cn * (2 * (H + 3) * Real.log (2 * (H + 3))) := by
          have : F_near.card = near.ncard := by
            rw [Set.ncard_eq_toFinset_card near hnear_fin]
          rw [this]; exact hCn
        have hterm : ∀ i ∈ F_near, ‖1 / (w - riemannXiZeros i) + 1 / riemannXiZeros i‖ ≤ 1 / δH + 2 := by
          intro i hi
          have hi_near : ‖riemannXiZeros i‖ ≤ 2 * (H + 3) := hnear_fin.mem_toFinset.mp hi
          have hd := havoid i hi_near
          have hdist : δH ≤ ‖w - riemannXiZeros i‖ := by
            calc δH ≤ abs (H - |(riemannXiZeros i).im|) := hd
              _ = abs (|w.im| - |(riemannXiZeros i).im|) := by rw [hw_im, hv]
              _ ≤ |w.im - (riemannXiZeros i).im| := abs_abs_sub_abs_le_abs_sub _ _
              _ = |(w - riemannXiZeros i).im| := by simp
              _ ≤ ‖w - riemannXiZeros i‖ := Complex.abs_im_le_norm _
          have hρ_ge : (1 / 2 : ℝ) ≤ ‖riemannXiZeros i‖ := by
            have := Complex.abs_re_le_norm (riemannXiZeros i)
            rwa [riemannXiZeros_re_eq_half i, abs_of_pos (by norm_num)] at this
          calc ‖1 / (w - riemannXiZeros i) + 1 / riemannXiZeros i‖
              ≤ ‖1 / (w - riemannXiZeros i)‖ + ‖1 / riemannXiZeros i‖ := norm_add_le _ _
            _ = 1 / ‖w - riemannXiZeros i‖ + 1 / ‖riemannXiZeros i‖ := by simp
            _ ≤ 1 / δH + 1 / (1 / 2) :=
                add_le_add (one_div_le_one_div_of_le hδH_pos hdist)
                  (one_div_le_one_div_of_le (by norm_num) hρ_ge)
            _ = 1 / δH + 2 := by norm_num
        calc ∑ i ∈ F_near, ‖1 / (w - riemannXiZeros i) + 1 / riemannXiZeros i‖
            ≤ ∑ _i ∈ F_near, (1 / δH + 2) := Finset.sum_le_sum hterm
          _ = (F_near.card : ℝ) * (1 / δH + 2) := by simp; ring
          _ ≤ (Cn * (2 * (H + 3) * Real.log (2 * (H + 3)))) * (1 / δH + 2) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
      have hFarBound : ∑' i : RiemannXiZerosIndex,
            (if i ∈ F_near then (0 : ℝ) else ‖1 / (w - riemannXiZeros i) + 1 / riemannXiZeros i‖) ≤
          2 * (H + 3) * (∑' i : RiemannXiZerosIndex, ‖(riemannXiZeros i)⁻¹‖ ^ 2) := by
        rw [← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun i => ?_)
          (hsum_pf.of_nonneg_of_le (fun i => by split_ifs <;> positivity) (fun i => by split_ifs <;> simp))
          (summable_inv_norm_sq_riemannXiZeros.mul_left _)
        by_cases hi : i ∈ F_near
        · simp only [hi, ↓reduceIte]; positivity
        · simp only [hi, ↓reduceIte]
          have hfar : 2 * (H + 3) < ‖riemannXiZeros i‖ := by
            have : i ∉ near := fun h => hi (hnear_fin.mem_toFinset.mpr h)
            exact lt_of_not_ge this
          have hρ0 : riemannXiZeros i ≠ 0 := riemannXiZeros_ne_zero i
          have hwρ : w - riemannXiZeros i ≠ 0 := sub_ne_zero.mpr (hne i)
          have hge : ‖riemannXiZeros i‖ / 2 ≤ ‖w - riemannXiZeros i‖ := by
            have h1 : ‖riemannXiZeros i‖ - ‖w‖ ≤ ‖w - riemannXiZeros i‖ := by
              rw [norm_sub_rev]; exact norm_sub_norm_le _ _
            linarith
          have hterm : 1 / (w - riemannXiZeros i) + 1 / riemannXiZeros i =
              w * (riemannXiZeros i)⁻¹ * (w - riemannXiZeros i)⁻¹ := by
            field_simp [hρ0, hwρ]; ring
          have hinv : ‖(w - riemannXiZeros i)⁻¹‖ ≤ 2 * ‖(riemannXiZeros i)⁻¹‖ := by
            rw [norm_inv, norm_inv, show 2 * ‖riemannXiZeros i‖⁻¹ = (‖riemannXiZeros i‖ / 2)⁻¹ by rw [inv_div]; ring]
            exact inv_anti₀ (by positivity [norm_pos_iff.mpr hρ0]) hge
          calc ‖1 / (w - riemannXiZeros i) + 1 / riemannXiZeros i‖
              = ‖w‖ * ‖(riemannXiZeros i)⁻¹‖ * ‖(w - riemannXiZeros i)⁻¹‖ := by
                rw [hterm, norm_mul, norm_mul]
            _ ≤ (H + 3) * ‖(riemannXiZeros i)⁻¹‖ * (2 * ‖(riemannXiZeros i)⁻¹‖) := by
                gcongr
            _ = 2 * (H + 3) * ‖(riemannXiZeros i)⁻¹‖ ^ 2 := by ring
      exact (norm_tsum_le_tsum_norm hsum_pf).trans (by rw [hsplit]; linarith)
    -- Bound remaining terms in `logDeriv_riemannZeta_eq`: `-1/w`, `-1/(w-1)`, `1/2 log π`, `-1/2 digamma(w/2)`
    have h1w : ‖1 / w‖ ≤ 1 := by
      rw [one_div, norm_inv]; exact inv_le_one_of_one_le₀ (by linarith)
    have h1w1 : ‖1 / (w - 1)‖ ≤ 1 := by
      rw [one_div, norm_inv]
      refine inv_le_one_of_one_le₀ ?_
      have := Complex.abs_im_le_norm (w - 1)
      simp only [Complex.sub_im, Complex.one_im, sub_zero, hw_im, hv] at this
      linarith
    have hlogpi : ‖(1 / 2 : ℂ) * (Real.log Real.pi : ℂ)‖ ≤ 1 := by
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))]
      linarith [log_pi_bounds.2]
    have hdig : ‖(1 / 2 : ℂ) * Complex.digamma (w / 2)‖ ≤ 1 / 2 * Real.log (H + 3) + 4 := by
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      have hw2_re : 0 < (w / 2).re := by rw [Complex.div_ofNat_re, hw_re]; linarith [hu.1]
      have hw2_ge1 : 1 ≤ ‖w / 2‖ := by
        rw [norm_div, Complex.norm_ofNat]; linarith
      have hd := Complex.norm_digamma_le hw2_re hw2_ge1
      have hlog_le : Real.log ‖w / 2‖ ≤ Real.log (H + 3) := by
        rw [norm_div, Complex.norm_ofNat]
        exact Real.log_le_log (by linarith) (by linarith)
      linarith [Real.pi_lt_d4]
    -- Triangle inequality
    calc ‖logDeriv riemannXi 0 - 1 / w - 1 / (w - 1) + 1 / 2 * (Real.log Real.pi : ℂ) -
            1 / 2 * Complex.digamma (w / 2) +
            ∑' i, (1 / (w - riemannXiZeros i) + 1 / riemannXiZeros i)‖
        ≤ ‖logDeriv riemannXi 0 - 1 / w - 1 / (w - 1) + 1 / 2 * (Real.log Real.pi : ℂ) -
            1 / 2 * Complex.digamma (w / 2)‖ +
          ‖∑' i, (1 / (w - riemannXiZeros i) + 1 / riemannXiZeros i)‖ := norm_add_le _ _
      _ ≤ ‖logDeriv riemannXi 0‖ + ‖1 / w‖ + ‖1 / (w - 1)‖ + ‖(1 / 2 : ℂ) * (Real.log Real.pi : ℂ)‖ +
            ‖(1 / 2 : ℂ) * Complex.digamma (w / 2)‖ +
            ‖∑' i, (1 / (w - riemannXiZeros i) + 1 / riemannXiZeros i)‖ := by
          have t1 := norm_sub_le (logDeriv riemannXi 0 - 1 / w - 1 / (w - 1) + 1 / 2 * (Real.log Real.pi : ℂ))
            (1 / 2 * Complex.digamma (w / 2))
          have t2 := norm_add_le (logDeriv riemannXi 0 - 1 / w - 1 / (w - 1))
            (1 / 2 * (Real.log Real.pi : ℂ))
          have t3 := norm_sub_le (logDeriv riemannXi 0 - 1 / w) (1 / (w - 1))
          have t4 := norm_sub_le (logDeriv riemannXi 0) (1 / w)
          linarith
      _ ≤ _ := by linarith
  -- Now split `x ∈ [-3/2, 2]` into `x ≥ 1/2` (direct) vs `x < 1/2` (functional equation at `1 - z`)!
  rcases le_or_gt (1 / 2 : ℝ) x with hx_ge | hx_lt
  · obtain ⟨hne, hb⟩ := hHalf x y ⟨hx_ge, by linarith [hx.2]⟩ hy
    exact ⟨hne, by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ H + 3)]⟩
  · -- `1 - (x + y*I) = (1 - x) + (-y)*I` has `1 - x ∈ (1/2, 5/2]` and `|-y| = H`!
    obtain ⟨hne1, hb1⟩ := hHalf (1 - x) (-y) ⟨by linarith, by linarith [hx.1]⟩ (by rwa [abs_neg])
    have hne : ∀ i : RiemannXiZerosIndex, (x : ℂ) + (y : ℂ) * I ≠ riemannXiZeros i := by
      intro i heq
      have hnorm : ‖riemannXiZeros i‖ ≤ 2 * (H + 3) := by
        rw [← heq]
        calc ‖(x : ℂ) + (y : ℂ) * I‖ ≤ |x| + |y| := by
              simpa using Complex.norm_le_abs_re_add_abs_im ((x : ℂ) + (y : ℂ) * I)
          _ ≤ 2 + H := by
              have : |x| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
              linarith
          _ ≤ 2 * (H + 3) := by linarith
      have hd := havoid i hnorm
      have him_eq : |(riemannXiZeros i).im| = H := by rw [← heq]; simpa using hy
      rw [him_eq, sub_self, abs_zero] at hd
      linarith
    refine ⟨hne, ?_⟩
    set w : ℂ := ((1 - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I
    have h1w : 1 - w = (x : ℂ) + (y : ℂ) * I := by dsimp only [w]; push_cast; ring
    have hw_int : ∀ n : ℤ, w ≠ (n : ℂ) := fun n hn => by
      have := congrArg Complex.im hn; simp [w] at this; rw [this, abs_zero] at hy; linarith
    have hw_ne0 : riemannZeta w ≠ 0 := by
      intro h0
      have hw_re := riemannZeta_re_mem_Ioo_of_eq_zero_of_im_ne_zero h0 (by simp [w]; intro h; rw [h, abs_zero] at hy; linarith)
      have hxi0 := (riemannXi_eq_zero_iff hw_re.1 hw_re.2).mpr h0
      exact riemannXi_ne_zero_of_forall_ne hne1 hxi0
    have hfe := logDeriv_riemannZeta_one_sub hw_int hw_ne0
    have heq : logDeriv riemannZeta ((x : ℂ) + (y : ℂ) * I) =
        -logDeriv riemannZeta w + Complex.log (2 * Real.pi) - Complex.digamma w +
          (Real.pi : ℂ) / 2 * Complex.tan ((Real.pi : ℂ) * w / 2) := by
      rw [← h1w]; linear_combination hfe
    rw [heq]
    have hlog2pi : ‖Complex.log (2 * (Real.pi : ℂ))‖ ≤ 2 := by
      have h2pi : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
      rw [h2pi, ← Complex.ofReal_log (by positivity), Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))]
      rw [← Real.exp_le_exp, Real.exp_log (by positivity)]
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [hsq]; nlinarith [Real.exp_one_gt_d9, Real.pi_lt_d4]
    have hdig : ‖Complex.digamma w‖ ≤ Real.log (H + 3) + 7 := by
      have hw_ge1 : 1 ≤ ‖w‖ := by
        have h1 := Complex.abs_im_le_norm w
        have hwim : w.im = -y := by simp [w]
        rw [hwim, abs_neg, hy] at h1
        linarith
      have hd := Complex.norm_digamma_le (by simp [w]; linarith) hw_ge1
      have hw_le : ‖w‖ ≤ H + 3 := by
        calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
          _ = |1 - x| + H := by simp [w, hy]
          _ ≤ 5 / 2 + H := by rw [abs_of_pos (by linarith)]; linarith [hx.1]
          _ ≤ H + 3 := by linarith
      have hlog_le : Real.log ‖w‖ ≤ Real.log (H + 3) := Real.log_le_log (by linarith) hw_le
      linarith [Real.pi_lt_d4]
    have htan : ‖(Real.pi : ℂ) / 2 * Complex.tan ((Real.pi : ℂ) * w / 2)‖ ≤ 4 := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        Complex.norm_ofNat]
      have him_tan : 1 ≤ |((Real.pi : ℂ) * w / 2).im| := by
        have : ((Real.pi : ℂ) * w / 2).im = Real.pi * (-y) / 2 := by simp [w]
        rw [this, abs_div, abs_mul, abs_neg, abs_of_pos Real.pi_pos,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), hy]
        nlinarith [Real.pi_gt_three]
      have ht := norm_tan_le_two_of_one_le_abs_im him_tan
      nlinarith [Real.pi_lt_d4, norm_nonneg (Complex.tan ((Real.pi : ℂ) * w / 2))]
    have htri : ‖-logDeriv riemannZeta w + Complex.log (2 * ↑Real.pi) - Complex.digamma w +
          ↑Real.pi / 2 * Complex.tan (↑Real.pi * w / 2)‖ ≤
        ‖logDeriv riemannZeta w‖ + ‖Complex.log (2 * ↑Real.pi)‖ + ‖Complex.digamma w‖ +
          ‖↑Real.pi / 2 * Complex.tan (↑Real.pi * w / 2)‖ := by
      have t1 := norm_add_le (-logDeriv riemannZeta w + Complex.log (2 * ↑Real.pi) - Complex.digamma w)
        (↑Real.pi / 2 * Complex.tan (↑Real.pi * w / 2))
      have t2 := norm_sub_le (-logDeriv riemannZeta w + Complex.log (2 * ↑Real.pi)) (Complex.digamma w)
      have t3 := norm_add_le (-logDeriv riemannZeta w) (Complex.log (2 * ↑Real.pi))
      rw [norm_neg] at t3
      linarith
    have hlog0 : 0 ≤ Real.log (H + 3) := Real.log_nonneg (by linarith)
    linarith

set_option maxHeartbeats 800000 in
/-- **Existence of zero-free horizontal heights `H k ∈ [k, k + 1]`** along which both top and
    bottom horizontal edges of the Hann explicit-formula rectangle vanish as `k → ∞`. -/
theorem exists_good_heights_horizontal_tendsto_zero {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    ∃ H : ℕ → ℝ,
      (∀ k : ℕ, 20 ≤ k → (k : ℝ) ≤ H k ∧ H k ≤ (k : ℝ) + 1) ∧
      (∀ k : ℕ, 20 ≤ k → ∀ i : RiemannXiZerosIndex, |(riemannXiZeros i).im| ≠ H k) ∧
      Tendsto (fun k : ℕ => Rectangle.horizontalEdge
        (fun s => (-logDeriv riemannZeta s) * Complex.exp (s * (t : ℂ)) * hannHat δ s / s)
        (H k) (-(3 / 2 : ℝ)) 2) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ => Rectangle.horizontalEdge
        (fun s => (-logDeriv riemannZeta s) * Complex.exp (s * (t : ℂ)) * hannHat δ s / s)
        (-(H k)) (-(3 / 2 : ℝ)) 2) atTop (𝓝 0) := by
  classical
  obtain ⟨Cn, hCn_pos, hCn_bound⟩ := exists_card_riemannXiZeros_le
  -- Choose `H k ∈ [k, k + 1]` via `exists_mem_Icc_forall_le_dist` for each `k ≥ 20`
  have hex : ∀ k : ℕ, ∃ hk : ℝ,
      (20 ≤ k → (k : ℝ) ≤ hk ∧ hk ≤ (k : ℝ) + 1 ∧
        ∀ i : RiemannXiZerosIndex, ‖riemannXiZeros i‖ ≤ 2 * (hk + 3) →
          1 / (4 * ((({i : RiemannXiZerosIndex | ‖riemannXiZeros i‖ ≤ 2 * ((k : ℝ) + 4)}.ncard : ℝ)) + 1)) ≤
            abs (hk - |(riemannXiZeros i).im|)) := by
    intro k
    by_cases hk20 : 20 ≤ k
    · set near : Set RiemannXiZerosIndex := {i | ‖riemannXiZeros i‖ ≤ 2 * ((k : ℝ) + 4)}
      have hfin : near.Finite := finite_setOf_norm_riemannXiZeros_le (2 * ((k : ℝ) + 4))
      set S : Finset ℝ := hfin.toFinset.image (fun i => |(riemannXiZeros i).im|)
      set δk : ℝ := 1 / (4 * ((near.ncard : ℝ) + 1))
      have hδk_pos : 0 < δk := by positivity
      have hScard : (S.card : ℝ) ≤ (near.ncard : ℝ) := by
        have h1 : S.card ≤ hfin.toFinset.card := Finset.card_image_le
        have h2 : hfin.toFinset.card = near.ncard := (Set.ncard_eq_toFinset_card near hfin).symm
        exact_mod_cast h1.trans_eq h2
      have hcond : 2 * δk * (S.card : ℝ) < ((k : ℝ) + 1) - (k : ℝ) := by
        have hden_pos : (0 : ℝ) < 4 * ((near.ncard : ℝ) + 1) := by positivity
        dsimp only [δk]
        rw [show ((k : ℝ) + 1) - (k : ℝ) = 1 by ring, mul_one_div, div_mul_eq_mul_div,
          div_lt_one hden_pos]
        linarith
      obtain ⟨r, hrIcc, hravoid⟩ := exists_mem_Icc_forall_le_dist hδk_pos hcond
      refine ⟨r, fun _ => ⟨hrIcc.1, hrIcc.2, fun i hi => ?_⟩⟩
      have hi_near : i ∈ near := by
        show ‖riemannXiZeros i‖ ≤ 2 * ((k : ℝ) + 4)
        linarith [hrIcc.2]
      exact hravoid |(riemannXiZeros i).im| (Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hi_near))
    · exact ⟨0, fun h => absurd h hk20⟩
  choose H hH using hex
  have hH_Icc : ∀ k : ℕ, 20 ≤ k → (k : ℝ) ≤ H k ∧ H k ≤ (k : ℝ) + 1 :=
    fun k hk => ⟨(hH k hk).1, (hH k hk).2.1⟩
  have hH_ne : ∀ k : ℕ, 20 ≤ k → ∀ i : RiemannXiZerosIndex, |(riemannXiZeros i).im| ≠ H k := by
    intro k hk i heq
    have hre := riemannXiZeros_re_eq_half i
    have hnorm : ‖riemannXiZeros i‖ ≤ 2 * (H k + 3) := by
      calc ‖riemannXiZeros i‖ ≤ |(riemannXiZeros i).re| + |(riemannXiZeros i).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ = 1 / 2 + H k := by rw [hre, abs_of_pos (by norm_num), heq]
        _ ≤ 2 * (H k + 3) := by linarith [(hH k hk).1]
    have hd := (hH k hk).2.2 i hnorm
    rw [heq, sub_self, abs_zero] at hd
    have hpos : (0 : ℝ) < 1 / (4 * ((({i : RiemannXiZerosIndex | ‖riemannXiZeros i‖ ≤ 2 * ((k : ℝ) + 4)}.ncard : ℝ)) + 1)) := by
      positivity
    linarith
  -- Common `Tendsto` proof for both `+H k` and `-H k`
  let f : ℂ → ℂ := fun s =>
    (-logDeriv riemannZeta s) * Complex.exp (s * (t : ℂ)) * hannHat δ s / s
  have hTendstoSign : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun k : ℕ => Rectangle.horizontalEdge f (sgn * H k) (-(3 / 2 : ℝ)) 2) atTop (𝓝 0) := by
    intro sgn hsgn
    set S2 : ℝ := ∑' i : RiemannXiZerosIndex, ‖(riemannXiZeros i)⁻¹‖ ^ 2
    have hS2_nonneg : 0 ≤ S2 := tsum_nonneg fun _ => sq_nonneg _
    set Et : ℝ := Real.exp (2 * |t|) * Real.exp (2 * δ)
    set B_log : ℝ := (‖logDeriv riemannXi 0‖ + 22) + (2 * Cn) * (8 * Cn + 6) * 64 + 2 * S2 + 16
    have hBlog_nonneg : 0 ≤ B_log := by positivity
    set M_const : ℝ := B_log * (2 * Real.pi ^ 2 * Et / δ ^ 3)
    have hbound : ∀ᶠ k : ℕ in atTop,
        ‖Rectangle.horizontalEdge f (sgn * H k) (-(3 / 2 : ℝ)) 2‖ ≤
          M_const * (((k : ℝ) + 4) ^ (5 / 2 : ℝ) / (k : ℝ) ^ 4) := by
      -- Threshold `K1` so `k ≥ 20` and `δ * k ≥ 2 * π` and `k ≥ 10`
      set K1 : ℕ := max 20 (Nat.ceil (2 * Real.pi / δ) + 10)
      filter_upwards [eventually_ge_atTop K1] with k hk
      have hk20 : 20 ≤ k := le_trans (le_max_left _ _) hk
      have hk_ge_ceil : 2 * Real.pi / δ + 10 ≤ (k : ℝ) := by
        have h1 : Nat.ceil (2 * Real.pi / δ) + 10 ≤ k := le_trans (le_max_right _ _) hk
        have h2 : 2 * Real.pi / δ ≤ (Nat.ceil (2 * Real.pi / δ) : ℝ) := Nat.le_ceil _
        have h3 : (Nat.ceil (2 * Real.pi / δ) : ℝ) + 10 ≤ (k : ℝ) := by exact_mod_cast h1
        linarith
      have hHk_lo : (k : ℝ) ≤ H k := (hH k hk20).1
      have hHk_hi : H k ≤ (k : ℝ) + 1 := (hH k hk20).2.1
      have hHk20 : 20 ≤ H k := by linarith [(show (20 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk20)]
      have hHk_pos : 0 < H k := by linarith
      have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith [(show (20 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk20)]
      set Ncard : ℝ := ({i : RiemannXiZerosIndex | ‖riemannXiZeros i‖ ≤ 2 * ((k : ℝ) + 4)}.ncard : ℝ)
      set δk : ℝ := 1 / (4 * (Ncard + 1))
      have hδk_pos : 0 < δk := by positivity
      have hδk_le : δk ≤ 1 := by
        dsimp only [δk]
        rw [div_le_one (by positivity)]
        have hNnn : (0 : ℝ) ≤ Ncard := Nat.cast_nonneg _
        linarith
      have hNcard_le : Ncard ≤ Cn * (2 * ((k : ℝ) + 4) * Real.log (2 * ((k : ℝ) + 4))) :=
        hCn_bound (2 * ((k : ℝ) + 4)) (by linarith)
      have hCnH : ({i : RiemannXiZerosIndex | ‖riemannXiZeros i‖ ≤ 2 * (H k + 3)}.ncard : ℝ) ≤
          Cn * (2 * (H k + 3) * Real.log (2 * (H k + 3))) :=
        hCn_bound (2 * (H k + 3)) (by linarith)
      have hlog_rpow : ∀ u : ℝ, 1 ≤ u → Real.log u ≤ 4 * u ^ (1 / 4 : ℝ) := by
        intro u hu
        have h1 : Real.log (u ^ (1 / 4 : ℝ)) ≤ u ^ (1 / 4 : ℝ) :=
          (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith) _)).trans (by linarith)
        rw [Real.log_rpow (by linarith)] at h1
        linarith
      have hpt : ∀ x ∈ Set.Icc (-(3 / 2 : ℝ)) 2,
          ‖f (Rectangle.xy x (sgn * H k))‖ ≤
            M_const * (((k : ℝ) + 4) ^ (5 / 2 : ℝ) / (k : ℝ) ^ 4) := by
        intro x hx
        have hy_abs : |sgn * H k| = H k := by
          rw [abs_mul, hsgn, one_mul, abs_of_pos hHk_pos]
        have ⟨_, hlogZ⟩ := norm_logDeriv_riemannZeta_horizontal_le hHk20 hδk_pos hδk_le hCn_pos hCnH
          (hH k hk20).2.2 hx hy_abs
        set u : ℝ := (k : ℝ) + 4
        have hu1 : 1 ≤ u := by linarith
        have hu20 : 20 ≤ u := by linarith
        have hu_pos : 0 < u := by linarith
        have h2u_ge1 : 1 ≤ 2 * u := by linarith
        have hlog2u_ge1 : 1 ≤ Real.log (2 * u) := by
          rw [← Real.exp_le_exp, Real.exp_log (by linarith)]
          linarith [Real.exp_one_lt_d9]
        have hlog2u : Real.log (2 * u) ≤ 4 * (2 * u) ^ (1 / 4 : ℝ) := hlog_rpow (2 * u) h2u_ge1
        have h2rpow : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
          have : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          simpa using this
        have hlog_u14 : Real.log (2 * u) ≤ 8 * u ^ (1 / 4 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) hu_pos.le] at hlog2u
          nlinarith [Real.rpow_nonneg hu_pos.le (1 / 4 : ℝ)]
        have hlog_sq : (Real.log (2 * u)) ^ 2 ≤ 64 * u ^ (1 / 2 : ℝ) := by
          have h1 : (Real.log (2 * u)) ^ 2 ≤ (8 * u ^ (1 / 4 : ℝ)) ^ 2 := by
            have h0 : 0 ≤ Real.log (2 * u) := by linarith
            nlinarith
          have h2 : (u ^ (1 / 4 : ℝ)) ^ 2 = u ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]; norm_num
          nlinarith
        have hu52_ge1 : 1 ≤ u ^ (5 / 2 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
        have hu_le_u52 : u ≤ u ^ (5 / 2 : ℝ) := by
          simpa using Real.rpow_le_rpow_of_exponent_le hu1 (show (1 : ℝ) ≤ 5 / 2 by norm_num)
        have hu14_le_u52 : u ^ (1 / 4 : ℝ) ≤ u ^ (5 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
        have hu2_u12 : u ^ 2 * u ^ (1 / 2 : ℝ) = u ^ (5 / 2 : ℝ) := by
          rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu_pos]; norm_num
        have hH3_le_u : H k + 3 ≤ u := by dsimp only [u]; linarith
        have hlogH_le : Real.log (2 * (H k + 3)) ≤ Real.log (2 * u) :=
          Real.log_le_log (by linarith) (by linarith)
        have hlogH_pos : 0 ≤ Real.log (2 * (H k + 3)) := Real.log_nonneg (by linarith)
        have h1_δk : 1 / δk + 2 ≤ (8 * Cn + 6) * (u * Real.log (2 * u)) := by
          have hinv : 1 / δk = 4 * (Ncard + 1) := by dsimp only [δk]; field_simp
          rw [hinv]
          have h1u : 1 ≤ u * Real.log (2 * u) := by nlinarith
          nlinarith [hNcard_le]
        have hprod_mid : (Cn * (2 * (H k + 3) * Real.log (2 * (H k + 3)))) * (1 / δk + 2) ≤
            (2 * Cn) * (8 * Cn + 6) * 64 * u ^ (5 / 2 : ℝ) := by
          have hA : Cn * (2 * (H k + 3) * Real.log (2 * (H k + 3))) ≤
              2 * Cn * (u * Real.log (2 * u)) := by
            have : (H k + 3) * Real.log (2 * (H k + 3)) ≤ u * Real.log (2 * u) :=
              mul_le_mul hH3_le_u hlogH_le hlogH_pos hu_pos.le
            nlinarith
          have hAB : (Cn * (2 * (H k + 3) * Real.log (2 * (H k + 3)))) * (1 / δk + 2) ≤
              (2 * Cn * (u * Real.log (2 * u))) * ((8 * Cn + 6) * (u * Real.log (2 * u))) :=
            mul_le_mul hA h1_δk (by positivity) (by positivity)
          have hsq : (u * Real.log (2 * u)) * (u * Real.log (2 * u)) ≤ 64 * u ^ (5 / 2 : ℝ) := by
            calc (u * Real.log (2 * u)) * (u * Real.log (2 * u))
                = u ^ 2 * (Real.log (2 * u)) ^ 2 := by ring
              _ ≤ u ^ 2 * (64 * u ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hlog_sq (sq_nonneg _)
              _ = 64 * u ^ (5 / 2 : ℝ) := by rw [← hu2_u12]; ring
          have hposC : 0 ≤ (2 * Cn) * (8 * Cn + 6) := by positivity
          calc (Cn * (2 * (H k + 3) * Real.log (2 * (H k + 3)))) * (1 / δk + 2)
              ≤ (2 * Cn) * (8 * Cn + 6) * ((u * Real.log (2 * u)) * (u * Real.log (2 * u))) := by linarith
            _ ≤ (2 * Cn) * (8 * Cn + 6) * (64 * u ^ (5 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hsq hposC
            _ = (2 * Cn) * (8 * Cn + 6) * 64 * u ^ (5 / 2 : ℝ) := by ring
        have hlogZ_u : ‖logDeriv riemannZeta (Rectangle.xy x (sgn * H k))‖ ≤ B_log * u ^ (5 / 2 : ℝ) := by
          have hL1 : ‖logDeriv riemannXi 0‖ + 22 ≤ (‖logDeriv riemannXi 0‖ + 22) * u ^ (5 / 2 : ℝ) :=
            le_mul_of_one_le_right (by positivity) hu52_ge1
          have hL3 : 2 * (H k + 3) * S2 ≤ 2 * S2 * u ^ (5 / 2 : ℝ) := by
            have : 2 * (H k + 3) ≤ 2 * u ^ (5 / 2 : ℝ) := by linarith
            nlinarith
          have hL4 : 2 * Real.log (H k + 3) ≤ 16 * u ^ (5 / 2 : ℝ) := by
            have h1 : Real.log (H k + 3) ≤ Real.log (2 * u) :=
              Real.log_le_log (by linarith) (by linarith)
            linarith
          change ‖logDeriv riemannZeta ((x : ℂ) + ((sgn * H k : ℝ) : ℂ) * I)‖ ≤ _
          dsimp only [B_log]
          linarith
        -- Now bound `‖exp(z * t) * hannHat δ z / z‖`
        set z : ℂ := Rectangle.xy x (sgn * H k)
        have hz_re : z.re = x := Rectangle.xy_re _ _
        have hz_im : z.im = sgn * H k := Rectangle.xy_im _ _
        have hx_abs : |x| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
        have hexp_zt : ‖Complex.exp (z * (t : ℂ))‖ ≤ Real.exp (2 * |t|) := by
          rw [Complex.norm_exp]
          apply Real.exp_le_exp.mpr
          have : (z * (t : ℂ)).re = x * t := by simp [hz_re]
          rw [this]
          calc x * t ≤ |x * t| := le_abs_self _
            _ = |x| * |t| := abs_mul _ _
            _ ≤ 2 * |t| := mul_le_mul_of_nonneg_right hx_abs (abs_nonneg _)
        -- Decay of `hannHat δ z`: `δ * H k ≥ 2 * π + 10 * δ` so `δ^2 (H k)^2 ≥ 4 π^2 + 100 δ^2`!
        have hdH : 2 * Real.pi + 10 * δ ≤ δ * H k := by
          have h1 : 2 * Real.pi + 10 * δ ≤ δ * (k : ℝ) := by
            have := mul_le_mul_of_nonneg_left hk_ge_ceil hδ.le
            have hlhs : δ * (2 * Real.pi / δ + 10) = 2 * Real.pi + 10 * δ := by field_simp [hδ.ne']
            linarith only [this, hlhs]
          nlinarith only [h1, hδ, hHk_lo]
        have hgap_half : (1 / 2 : ℝ) * δ ^ 2 * (H k) ^ 2 ≤
            δ ^ 2 * (sgn * H k) ^ 2 - δ ^ 2 * x ^ 2 - Real.pi ^ 2 := by
          have hsq1 : (2 * Real.pi + 10 * δ) ^ 2 ≤ (δ * H k) ^ 2 := by
            nlinarith only [hdH, Real.pi_pos, hδ]
          have hsgn2 : (sgn * H k) ^ 2 = (H k) ^ 2 := by
            rw [mul_pow, ← sq_abs sgn, hsgn, one_pow, one_mul]
          have hx2 : x ^ 2 ≤ 4 := by nlinarith only [hx_abs, sq_abs x, abs_nonneg x]
          have hdx2 : δ ^ 2 * x ^ 2 ≤ 4 * δ ^ 2 := by nlinarith only [hx2, sq_nonneg δ]
          rw [hsgn2]
          nlinarith only [hsq1, hdx2, Real.pi_pos, hδ]
        have him : Real.pi ^ 2 + δ ^ 2 * z.re ^ 2 < δ ^ 2 * z.im ^ 2 := by
          rw [hz_re, hz_im]
          have hpos : 0 < δ ^ 2 * (H k) ^ 2 := by positivity
          linarith only [hgap_half, hpos]
        have hdec := norm_hannHat_decay hδ him
        rw [hz_re, hz_im, hy_abs] at hdec
        have hhat_z : ‖hannHat δ z‖ ≤ 2 * Real.pi ^ 2 * Real.exp (2 * δ) / (δ ^ 3 * (k : ℝ) ^ 3) := by
          have hexp2 : Real.exp (δ * |x|) ≤ Real.exp (2 * δ) :=
            Real.exp_le_exp.mpr (by nlinarith only [hx_abs, hδ])
          have hden_ge : δ * H k * ((1 / 2 : ℝ) * δ ^ 2 * (H k) ^ 2) ≤
              δ * H k * (δ ^ 2 * (sgn * H k) ^ 2 - δ ^ 2 * x ^ 2 - Real.pi ^ 2) :=
            mul_le_mul_of_nonneg_left hgap_half (by positivity)
          have hstep1 : ‖hannHat δ z‖ ≤
              Real.pi ^ 2 * Real.exp (2 * δ) / (δ * H k * ((1 / 2 : ℝ) * δ ^ 2 * (H k) ^ 2)) :=
            hdec.trans (div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hexp2 (by positivity)) (by positivity) hden_ge)
          have hstep2 : Real.pi ^ 2 * Real.exp (2 * δ) / (δ * H k * ((1 / 2 : ℝ) * δ ^ 2 * (H k) ^ 2)) =
              2 * Real.pi ^ 2 * Real.exp (2 * δ) / (δ ^ 3 * (H k) ^ 3) := by
            field_simp [hδ.ne', hHk_pos.ne']
          rw [hstep2] at hstep1
          refine hstep1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk_pos.le hHk_lo 3) (by positivity)
        have hinv_z : 1 / ‖z‖ ≤ 1 / (k : ℝ) := by
          refine one_div_le_one_div_of_le hk_pos ?_
          have h1 := Complex.abs_im_le_norm z
          rw [hz_im, hy_abs] at h1
          linarith only [h1, hHk_lo]
        -- Combine all 4 factors of `f z`
        dsimp only [f]
        rw [norm_div, norm_mul, norm_mul, norm_neg, div_eq_mul_inv]
        have h4 : ‖logDeriv riemannZeta z‖ * ‖Complex.exp (z * (t : ℂ))‖ * ‖hannHat δ z‖ * ‖z‖⁻¹ ≤
            (B_log * u ^ (5 / 2 : ℝ)) * Real.exp (2 * |t|) *
              (2 * Real.pi ^ 2 * Real.exp (2 * δ) / (δ ^ 3 * (k : ℝ) ^ 3)) * (1 / (k : ℝ)) := by
          have h12 : ‖logDeriv riemannZeta z‖ * ‖Complex.exp (z * (t : ℂ))‖ ≤
              (B_log * u ^ (5 / 2 : ℝ)) * Real.exp (2 * |t|) :=
            mul_le_mul hlogZ_u hexp_zt (norm_nonneg _) (by positivity)
          have h123 : ‖logDeriv riemannZeta z‖ * ‖Complex.exp (z * (t : ℂ))‖ * ‖hannHat δ z‖ ≤
              (B_log * u ^ (5 / 2 : ℝ)) * Real.exp (2 * |t|) *
                (2 * Real.pi ^ 2 * Real.exp (2 * δ) / (δ ^ 3 * (k : ℝ) ^ 3)) :=
            mul_le_mul h12 hhat_z (norm_nonneg _) (by positivity)
          exact mul_le_mul h123 (by simpa [one_div] using hinv_z) (by positivity) (by positivity)
        refine h4.trans_eq ?_
        dsimp only [M_const, Et]
        field_simp [hδ.ne', hk_pos.ne']
      -- Integrate pointwise bound over `x ∈ [-3/2, 2]` and divide by `2π`
      rw [Rectangle.horizontalEdge, norm_div, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
      have hint_norm : ‖∫ x in (-(3 / 2 : ℝ))..2, f (Rectangle.xy x (sgn * H k))‖ ≤
          M_const * (((k : ℝ) + 4) ^ (5 / 2 : ℝ) / (k : ℝ) ^ 4) * |2 - -(3 / 2 : ℝ)| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
        rw [Set.uIoc_of_le (by norm_num)] at hx
        exact hpt x (Set.Ioc_subset_Icc_self hx)
      have hlen : |2 - -(3 / 2 : ℝ)| / (2 * Real.pi) ≤ 1 := by
        rw [show (2 - -(3 / 2 : ℝ)) = 7 / 2 by norm_num, abs_of_pos (by norm_num),
          div_le_one (by positivity)]
        linarith [Real.pi_gt_three]
      calc ‖∫ x in (-(3 / 2 : ℝ))..2, f (Rectangle.xy x (sgn * H k))‖ / (2 * Real.pi)
          ≤ (M_const * (((k : ℝ) + 4) ^ (5 / 2 : ℝ) / (k : ℝ) ^ 4) * |2 - -(3 / 2 : ℝ)|) /
              (2 * Real.pi) := div_le_div_of_nonneg_right hint_norm (by positivity)
        _ = (M_const * (((k : ℝ) + 4) ^ (5 / 2 : ℝ) / (k : ℝ) ^ 4)) *
              (|2 - -(3 / 2 : ℝ)| / (2 * Real.pi)) := by ring
        _ ≤ M_const * (((k : ℝ) + 4) ^ (5 / 2 : ℝ) / (k : ℝ) ^ 4) :=
            mul_le_of_le_one_right (by positivity) hlen
    -- Finally, `((k + 4)^(5/2) / k^4) → 0` as `k → ∞`!
    have hzero : Tendsto (fun k : ℕ => M_const * (((k : ℝ) + 4) ^ (5 / 2 : ℝ) / (k : ℝ) ^ 4)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun k : ℕ => ((k : ℝ) + 4) ^ (5 / 2 : ℝ) / (k : ℝ) ^ 4) atTop (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun k : ℕ => (32 : ℝ) / (k : ℝ)) ?_ ?_
        · filter_upwards [eventually_ge_atTop 4] with k hk
          have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
          rw [Real.norm_of_nonneg (by positivity)]
          have h1 : ((k : ℝ) + 4) ^ (5 / 2 : ℝ) ≤ (2 * (k : ℝ)) ^ (3 : ℝ) := by
            calc ((k : ℝ) + 4) ^ (5 / 2 : ℝ) ≤ (2 * (k : ℝ)) ^ (5 / 2 : ℝ) :=
                  Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
              _ ≤ (2 * (k : ℝ)) ^ (3 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          have h2 : (2 * (k : ℝ)) ^ (3 : ℝ) = 8 * (k : ℝ) ^ 3 := by
            rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
          rw [h2] at h1
          calc ((k : ℝ) + 4) ^ (5 / 2 : ℝ) / (k : ℝ) ^ 4
              ≤ (8 * (k : ℝ) ^ 3) / (k : ℝ) ^ 4 := div_le_div_of_nonneg_right h1 (by positivity)
            _ = 8 / (k : ℝ) := by field_simp [hk_pos.ne']
            _ ≤ 32 / (k : ℝ) := div_le_div_of_nonneg_right (by norm_num) hk_pos.le
        · simpa using (tendsto_const_nhds (x := (32 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
      simpa using hpow.const_mul M_const
    exact squeeze_zero_norm' hbound hzero
  refine ⟨H, hH_Icc, hH_ne, ?_, ?_⟩
  · simpa only [one_mul] using hTendstoSign 1 (by norm_num)
  · simpa only [neg_one_mul] using hTendstoSign (-1) (by norm_num)

end
end Buthe.Opt.Stage3ContourBounds
