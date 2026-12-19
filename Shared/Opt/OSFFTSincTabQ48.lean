import Opt.Stage2TopWindowGlue
import Opt.OSFFTV53Bridge

/-!
# Ultra-Fast Pre-Verified Q48 Tabulated Gaussian-Sinc & Window-Amortized Verifier (`OSFFTSincTabQ48`)

Eliminates the `2,733 ms/zero` `F128` sinc kernel bottleneck in `Stage2TopWindowGlue.checkSincBracketCert128`
via four complementary compile-time / window-amortized optimizations:

1. **Compile-Time Verified `13 × 64` Cubic Q48 Lookup Table (`tabBlk0 .. tabBlk12`)**:
   Pre-tabulates `g(x) = gaussSinc (212/100) x` on `[0, 13]` in `13` integer-unit blocks of `64` cells
   (`h = 1/64`, `|δ| ≤ 1/128`), packing `(c0, c1, c2, c3)` as four 64-bit `B48`-biased Q48 integers
   per cell. Analytic Leibniz bound `|g⁽⁴⁾(x)| ≤ 40` proves Taylor-3 error `≤ 6.21 × 10⁻⁹` everywhere,
   yielding `epsWeight ≤ 2,815,000 / 2⁴⁸ ≈ 1.0 × 10⁻⁸` (`1,100×` below the 26-pt truncation budget).
   All `832` cells are verified ONCE at library compile time in `F128` (zero per-zero `F128` weight cost!).
2. **Window-Amortized `SincWindowAnchor` (`checkSincWindowAnchor`)**:
   Verifies `Nyq`, `t/(2π) ≥ 16`, `ν = ⌊√(t/(2π))⌋`, `t⁻¹/⁴`, `errRS₀`, quadratic turns96 `θ(t) - (log ν / 2) t`
   Taylor coefficients, and linear `p(t) = √(t/(2π)) - ν` Taylor coefficients ONCE per window in `F128`.
   Per-endpoint rotation (`cosSinTurns48`) and RS correction (`correctionN48`) run in pure `Nat` (`< 0.1 ms`).
3. **Fast Deduplicated Pure-`Nat` Grid-Sample Extractor (`checkGridSamplesTabQ48`)**:
   Extracts unique grid indices `(m, sVal)` using quadratic turns96 + `cosSinTurns48` instead of per-sample `cosSin128`.
4. **Zero-Sinc Touching-Grid Nudge Eliminator (`checkTouchNudgeBracket`)**:
   Resolves touching coarse brackets `(m-1, m)` / `(m, m+1)` via the `15`-line `centeredMainPoly` Lipschitz
   bound `‖S_c(t + δ) - S_c(t)‖ ≤ √ν · log ν · |δ|` (`~0.0056` for `δ = 2⁻²⁰`), requiring **0** sinc calls!

ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`.
-/

namespace Buthe.Opt.OSFFTSincTabQ48

open Complex Real Finset MeasureTheory Filter Set Topology Native Enclosure Zeta.RiemannSiegel
open Buthe Buthe.StageTwo Buthe.StageTwo.FastStage2 Buthe.StageTwo.Opt
open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge Buthe.StageTwo.Opt.OSChunked
open Buthe.StageTwo.Opt.OSV4 Buthe.StageTwo.Opt.OSV5P3 Buthe.StageTwo.Opt.OSV53P3 Buthe.StageTwo.Opt.OSV53Bridge
open Buthe.Opt.OSFFTSincNarrow Buthe.Opt.OSFFTSincBridge Buthe.Opt.Stage2TopWindowGlue
open Buthe.Opt.OneShotZeroBracket Buthe.Opt.Stage2ClosedWindowDemo
open Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3BandlimitedWeighted
open Buthe.Opt.Stage3BandlimitedKernel Buthe.Opt.Stage3BandlimitedEndToEnd
open scoped Real

set_option maxHeartbeats 400000

/-! ### 1. Analytic 4th-Derivative Bound `|g⁽⁴⁾(x)| ≤ 40` & Cubic Taylor Remainder -/

section Analytic

/-- Exact Gaussian decay constant `a = 1 / (2 · (212/100)²) = 625 / 5618`. -/
noncomputable def gAlpha : ℝ := 625 / 5618

lemma gAlpha_eq : gAlpha = 1 / (2 * ((212 : ℝ) / 100) ^ 2) := by
  unfold gAlpha; norm_num

lemma gAlpha_pos : 0 < gAlpha := by unfold gAlpha; positivity

/-- Complex `k`-th derivative of `sinc(π x)` via `∫_{-1/2}^{1/2} (2π i s)^k exp(2π i s x) ds`. -/
noncomputable def sincDerivC (k : ℕ) (x : ℝ) : ℂ :=
  ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
    (2 * (Real.pi : ℂ) * I * (s : ℂ)) ^ k *
      Complex.exp (2 * (Real.pi : ℂ) * I * (s : ℂ) * (x : ℂ))

/-- Real `k`-th derivative of `sinc(π x)`. -/
noncomputable def sincDerivR (k : ℕ) (x : ℝ) : ℝ := (sincDerivC k x).re

lemma sincDerivR_zero (x : ℝ) : sincDerivR 0 x = sincPi x := by
  unfold sincDerivR sincDerivC
  simp only [pow_zero, one_mul, ← sincPi_eq_integral, Complex.ofReal_re]

lemma hasDerivAt_sincDerivC (k : ℕ) (x : ℝ) :
    HasDerivAt (sincDerivC k) (sincDerivC (k + 1) x) x := by
  set F : ℝ → ℝ → ℂ := fun y s =>
    (2 * (Real.pi : ℂ) * I * (s : ℂ)) ^ k *
      Complex.exp (2 * (Real.pi : ℂ) * I * (s : ℂ) * (y : ℂ))
  set F' : ℝ → ℝ → ℂ := fun y s =>
    (2 * (Real.pi : ℂ) * I * (s : ℂ)) ^ (k + 1) *
      Complex.exp (2 * (Real.pi : ℂ) * I * (s : ℂ) * (y : ℂ))
  have hle : (-1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ))) :=
    Eventually.of_forall fun y =>
      (by fun_prop : Continuous (F y)).aestronglyMeasurable
  have h2 : IntervalIntegrable (F x) volume (-1 / 2) (1 / 2) :=
    (by fun_prop : Continuous (F x)).intervalIntegrable _ _
  have h3 : AEStronglyMeasurable (F' x) (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ))) :=
    (by fun_prop : Continuous (F' x)).aestronglyMeasurable
  have h4 : ∀ᵐ s ∂volume, s ∈ Set.uIoc (-1 / 2 : ℝ) (1 / 2 : ℝ) →
      ∀ y ∈ Metric.ball x 1, ‖F' y s‖ ≤ (Real.pi) ^ (k + 1) := by
    refine Eventually.of_forall fun s hs y _ => ?_
    rw [Set.uIoc_of_le hle] at hs
    dsimp only [F']
    rw [norm_mul, norm_pow]
    have hexp1 : ‖Complex.exp (2 * (Real.pi : ℂ) * I * (s : ℂ) * (y : ℂ))‖ = 1 := by
      have harg : 2 * (Real.pi : ℂ) * I * (s : ℂ) * (y : ℂ) = ((2 * Real.pi * s * y : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [harg]; exact Complex.norm_exp_ofReal_mul_I _
    rw [hexp1, mul_one]
    have hnorm : ‖2 * (Real.pi : ℂ) * I * (s : ℂ)‖ ≤ Real.pi := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
      have hsabs : |s| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
      nlinarith [Real.pi_pos]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm (k + 1)
  have h5 : IntervalIntegrable (fun _ : ℝ => Real.pi ^ (k + 1)) volume (-1 / 2) (1 / 2) :=
    intervalIntegrable_const
  have h6 : ∀ᵐ s ∂volume, s ∈ Set.uIoc (-1 / 2 : ℝ) (1 / 2 : ℝ) →
      ∀ y ∈ Metric.ball x 1, HasDerivAt (fun z => F z s) (F' y s) y := by
    refine Eventually.of_forall fun s _ y _ => ?_
    dsimp only [F, F']
    set c : ℂ := 2 * (Real.pi : ℂ) * I * (s : ℂ)
    have hd1 : HasDerivAt (fun z : ℝ => c * (z : ℂ)) c y := by
      simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul c
    have hd2 := ((Complex.hasDerivAt_exp (c * (y : ℂ))).comp y hd1).const_mul (c ^ k)
    exact hd2.congr_deriv (by rw [pow_succ]; ring)
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun y => (by fun_prop : Continuous (F y)).aestronglyMeasurable)
    h2 (by fun_prop : Continuous (F' x)).aestronglyMeasurable h4 h5 h6
  exact hres.2

lemma hasDerivAt_sincDerivR (k : ℕ) (x : ℝ) :
    HasDerivAt (sincDerivR k) (sincDerivR (k + 1) x) x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_sincDerivC k x)

lemma abs_sincDerivR_le (k : ℕ) (x : ℝ) :
    |sincDerivR k x| ≤ Real.pi ^ k / ((k : ℝ) + 1) := by
  have hre : |sincDerivR k x| ≤ ‖sincDerivC k x‖ := Complex.abs_re_le_norm _
  have hle : (-1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
  have hbound : ‖sincDerivC k x‖ ≤ ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (2 * Real.pi * |s|) ^ k := by
    refine intervalIntegral.norm_integral_le_of_norm_le hle
      (Eventually.of_forall fun s _ => ?_)
      ((by fun_prop : Continuous fun s : ℝ => (2 * Real.pi * |s|) ^ k).intervalIntegrable _ _)
    rw [norm_mul, norm_pow]
    have hexp1 : ‖Complex.exp (2 * (Real.pi : ℂ) * I * (s : ℂ) * (x : ℂ))‖ = 1 := by
      have harg : 2 * (Real.pi : ℂ) * I * (s : ℂ) * (x : ℂ) = ((2 * Real.pi * s * x : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [harg]; exact Complex.norm_exp_ofReal_mul_I _
    rw [hexp1, mul_one, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  have heval : ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (2 * Real.pi * |s|) ^ k =
      Real.pi ^ k / ((k : ℝ) + 1) := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous fun s : ℝ => (2 * Real.pi * |s|) ^ k).intervalIntegrable (μ := volume) (-1 / 2) 0)
      ((by fun_prop : Continuous fun s : ℝ => (2 * Real.pi * |s|) ^ k).intervalIntegrable (μ := volume) 0 (1 / 2))).symm
    rw [hsplit]
    have hR : ∫ s in (0 : ℝ)..(1 / 2 : ℝ), (2 * Real.pi * |s|) ^ k =
        Real.pi ^ k / (2 * ((k : ℝ) + 1)) := by
      have hcongr : ∫ s in (0 : ℝ)..(1 / 2 : ℝ), (2 * Real.pi * |s|) ^ k =
          ∫ s in (0 : ℝ)..(1 / 2 : ℝ), (2 * Real.pi) ^ k * s ^ k := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
        rw [abs_of_nonneg hs.1, mul_pow]
      rw [hcongr, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hpow : (2 * Real.pi) ^ k * (1 / 2 : ℝ) ^ (k + 1) = Real.pi ^ k / 2 := by
        rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num; ring
      rw [← mul_div_assoc, hpow, div_div, mul_comm]
    have hL : ∫ s in (-1 / 2 : ℝ)..(0 : ℝ), (2 * Real.pi * |s|) ^ k =
        Real.pi ^ k / (2 * ((k : ℝ) + 1)) := by
      have hsub := intervalIntegral.integral_comp_neg (f := fun s : ℝ => (2 * Real.pi * |s|) ^ k)
        (a := (-1 / 2 : ℝ)) (b := 0)
      simp only [abs_neg, neg_zero] at hsub
      rw [show -(-1 / 2 : ℝ) = 1 / 2 by norm_num] at hsub
      rw [hsub]; exact hR
    rw [hL, hR]
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hk1]; ring
  linarith [hre, hbound, heval]

end Analytic

section AnalyticContinued

lemma sincDerivR_closed_pos {x : ℝ} (hx : 0 < x) :
    let v := Real.pi * x
    let f0 := Real.sin v / v
    let f1 := (Real.pi * Real.cos v - Real.pi * f0) / v
    let f2 := (-(Real.pi ^ 2) * Real.sin v - 2 * Real.pi * f1) / v
    let f3 := (-(Real.pi ^ 3) * Real.cos v - 3 * Real.pi * f2) / v
    sincDerivR 0 x = f0 ∧ sincDerivR 1 x = f1 ∧ sincDerivR 2 x = f2 ∧ sincDerivR 3 x = f3 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hvPos : ∀ y : ℝ, 0 < y → Real.pi * y ≠ 0 := fun y hy => mul_ne_zero hpi.ne' hy.ne'
  set F0 : ℝ → ℝ := fun y => Real.sin (Real.pi * y) / (Real.pi * y)
  set F1 : ℝ → ℝ := fun y => (Real.pi * Real.cos (Real.pi * y) - Real.pi * F0 y) / (Real.pi * y)
  set F2 : ℝ → ℝ := fun y => (-(Real.pi ^ 2) * Real.sin (Real.pi * y) - 2 * Real.pi * F1 y) / (Real.pi * y)
  set F3 : ℝ → ℝ := fun y => (-(Real.pi ^ 3) * Real.cos (Real.pi * y) - 3 * Real.pi * F2 y) / (Real.pi * y)
  have hEq0 : ∀ y : ℝ, 0 < y → sincDerivR 0 y = F0 y := by
    intro y hy
    rw [sincDerivR_zero]; unfold sincPi Real.sinc F0
    exact ite_eq_right_iff.mpr fun h => absurd h (hvPos y hy)
  have hD0 : ∀ y : ℝ, 0 < y → HasDerivAt F0 (F1 y) y := by
    intro y hy
    have hvy := hvPos y hy
    have hlin : HasDerivAt (fun t => Real.pi * t) Real.pi y := by
      simpa using (hasDerivAt_id y).const_mul Real.pi
    have hsin : HasDerivAt (fun t => Real.sin (Real.pi * t)) (Real.cos (Real.pi * y) * Real.pi) y :=
      (Real.hasDerivAt_sin (Real.pi * y)).comp y hlin
    exact (hsin.div hlin hvy).congr_deriv (by dsimp only [F1, F0]; field_simp [hvy, hpi.ne'])
  have hEq1 : ∀ y : ℝ, 0 < y → sincDerivR 1 y = F1 y := by
    intro y hy
    have hloc : sincDerivR 0 =ᶠ[𝓝 y] F0 :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioi 0, Ioi_mem_nhds hy, fun z hz => hEq0 z hz⟩
    exact (hasDerivAt_sincDerivR 0 y).unique ((hD0 y hy).congr_of_eventuallyEq hloc)
  have hD1 : ∀ y : ℝ, 0 < y → HasDerivAt F1 (F2 y) y := by
    intro y hy
    have hvy := hvPos y hy
    have hlin : HasDerivAt (fun t => Real.pi * t) Real.pi y := by
      simpa using (hasDerivAt_id y).const_mul Real.pi
    have hcos : HasDerivAt (fun t => Real.pi * Real.cos (Real.pi * t))
        (Real.pi * (-(Real.sin (Real.pi * y)) * Real.pi)) y :=
      ((Real.hasDerivAt_cos (Real.pi * y)).comp y hlin).const_mul Real.pi
    have hnum : HasDerivAt (fun t => Real.pi * Real.cos (Real.pi * t) - Real.pi * F0 t)
        (Real.pi * (-(Real.sin (Real.pi * y)) * Real.pi) - Real.pi * F1 y) y :=
      hcos.sub ((hD0 y hy).const_mul Real.pi)
    exact (hnum.div hlin hvy).congr_deriv (by dsimp only [F2, F1, F0]; field_simp [hvy, hpi.ne']; ring)
  have hEq2 : ∀ y : ℝ, 0 < y → sincDerivR 2 y = F2 y := by
    intro y hy
    have hloc : sincDerivR 1 =ᶠ[𝓝 y] F1 :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioi 0, Ioi_mem_nhds hy, fun z hz => hEq1 z hz⟩
    exact (hasDerivAt_sincDerivR 1 y).unique ((hD1 y hy).congr_of_eventuallyEq hloc)
  have hD2 : ∀ y : ℝ, 0 < y → HasDerivAt F2 (F3 y) y := by
    intro y hy
    have hvy := hvPos y hy
    have hlin : HasDerivAt (fun t => Real.pi * t) Real.pi y := by
      simpa using (hasDerivAt_id y).const_mul Real.pi
    have hsin : HasDerivAt (fun t => -(Real.pi ^ 2) * Real.sin (Real.pi * t))
        (-(Real.pi ^ 2) * (Real.cos (Real.pi * y) * Real.pi)) y :=
      ((Real.hasDerivAt_sin (Real.pi * y)).comp y hlin).const_mul (-(Real.pi ^ 2))
    have hnum : HasDerivAt (fun t => -(Real.pi ^ 2) * Real.sin (Real.pi * t) - 2 * Real.pi * F1 t)
        (-(Real.pi ^ 2) * (Real.cos (Real.pi * y) * Real.pi) - 2 * Real.pi * F2 y) y :=
      hsin.sub ((hD1 y hy).const_mul (2 * Real.pi))
    exact (hnum.div hlin hvy).congr_deriv (by dsimp only [F3, F2, F1, F0]; field_simp [hvy, hpi.ne']; ring)
  have hEq3 : ∀ y : ℝ, 0 < y → sincDerivR 3 y = F3 y := by
    intro y hy
    have hloc : sincDerivR 2 =ᶠ[𝓝 y] F2 :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioi 0, Ioi_mem_nhds hy, fun z hz => hEq2 z hz⟩
    exact (hasDerivAt_sincDerivR 2 y).unique ((hD2 y hy).congr_of_eventuallyEq hloc)
  exact ⟨hEq0 x hx, hEq1 x hx, hEq2 x hx, hEq3 x hx⟩

noncomputable def gExp0 (x : ℝ) : ℝ := Real.exp (-gAlpha * x ^ 2)
noncomputable def gExp1 (x : ℝ) : ℝ := -2 * gAlpha * x * gExp0 x
noncomputable def gExp2 (x : ℝ) : ℝ := (4 * gAlpha ^ 2 * x ^ 2 - 2 * gAlpha) * gExp0 x
noncomputable def gExp3 (x : ℝ) : ℝ := (-8 * gAlpha ^ 3 * x ^ 3 + 12 * gAlpha ^ 2 * x) * gExp0 x
noncomputable def gExp4 (x : ℝ) : ℝ :=
  (16 * gAlpha ^ 4 * x ^ 4 - 48 * gAlpha ^ 3 * x ^ 2 + 12 * gAlpha ^ 2) * gExp0 x

lemma hasDerivAt_gExp0 (x : ℝ) : HasDerivAt gExp0 (gExp1 x) x := by
  have h1 : HasDerivAt (fun t => -gAlpha * t ^ 2) (-2 * gAlpha * x) x :=
    ((hasDerivAt_pow 2 x).const_mul (-gAlpha)).congr_deriv (by ring)
  exact ((Real.hasDerivAt_exp (-gAlpha * x ^ 2)).comp x h1).congr_deriv (by unfold gExp1 gExp0; ring)

lemma hasDerivAt_gExp1 (x : ℝ) : HasDerivAt gExp1 (gExp2 x) x := by
  have h1 : HasDerivAt (fun t => -2 * gAlpha * t) (-2 * gAlpha) x := by
    simpa using (hasDerivAt_id x).const_mul (-2 * gAlpha)
  exact (h1.mul (hasDerivAt_gExp0 x)).congr_deriv (by unfold gExp2 gExp1 gExp0; ring)

lemma hasDerivAt_gExp2 (x : ℝ) : HasDerivAt gExp2 (gExp3 x) x := by
  have h1 : HasDerivAt (fun t => 4 * gAlpha ^ 2 * t ^ 2 - 2 * gAlpha) (8 * gAlpha ^ 2 * x) x :=
    (((hasDerivAt_pow 2 x).const_mul (4 * gAlpha ^ 2)).sub_const (2 * gAlpha)).congr_deriv (by ring)
  exact (h1.mul (hasDerivAt_gExp0 x)).congr_deriv (by unfold gExp3 gExp1 gExp0; ring)

lemma hasDerivAt_gExp3 (x : ℝ) : HasDerivAt gExp3 (gExp4 x) x := by
  have h1 : HasDerivAt (fun t => -8 * gAlpha ^ 3 * t ^ 3 + 12 * gAlpha ^ 2 * t)
      (-24 * gAlpha ^ 3 * x ^ 2 + 12 * gAlpha ^ 2) x := by
    have ha : HasDerivAt (fun t => -8 * gAlpha ^ 3 * t ^ 3) (-24 * gAlpha ^ 3 * x ^ 2) x :=
      ((hasDerivAt_pow 3 x).const_mul (-8 * gAlpha ^ 3)).congr_deriv (by ring)
    have hb : HasDerivAt (fun t => 12 * gAlpha ^ 2 * t) (12 * gAlpha ^ 2) x := by
      simpa using (hasDerivAt_id x).const_mul (12 * gAlpha ^ 2)
    exact ha.add hb
  exact (h1.mul (hasDerivAt_gExp0 x)).congr_deriv (by unfold gExp4 gExp1 gExp0; ring)

private lemma quad_le_exp {u : ℝ} (hu : 0 ≤ u) : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma abs_gExp_bounds (x : ℝ) :
    |gExp0 x| ≤ 1 ∧ |gExp1 x| ≤ 34 / 100 ∧ |gExp2 x| ≤ 25 / 100 ∧
    |gExp3 x| ≤ 55 / 100 ∧ |gExp4 x| ≤ 65 / 100 := by
  set u : ℝ := gAlpha * x ^ 2
  have hu : 0 ≤ u := mul_nonneg gAlpha_pos.le (sq_nonneg x)
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have hgExp0_eq : gExp0 x = (Real.exp u)⁻¹ := by
    unfold gExp0; rw [← Real.exp_neg]; congr 1; dsimp only [u]; ring
  have hq := quad_le_exp hu
  have hα : gAlpha = 625 / 5618 := rfl
  have hαSq : Real.sqrt gAlpha ≤ 34 / 100 := by
    rw [Real.sqrt_le_left (by norm_num), hα]; norm_num
  have hrt : Real.sqrt u = Real.sqrt gAlpha * |x| := by
    dsimp only [u]; rw [Real.sqrt_mul gAlpha_pos.le, Real.sqrt_sq_eq_abs]
  have hr_le : Real.sqrt u ≤ (1 + u) / 2 := by
    have hsq : 0 ≤ (Real.sqrt u - 1) ^ 2 := sq_nonneg _
    have hsq2 : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt hu
    nlinarith
  have hr3_le : u * Real.sqrt u ≤ u + u ^ 2 / 2 := by
    have h1 : 0 ≤ u * ((Real.sqrt u - 1) ^ 2 + 1) := by positivity
    have hsq2 : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt hu
    nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hgExp0_eq, abs_of_pos (inv_pos.mpr hexp_pos), inv_le_one_iff₀]; right; nlinarith [sq_nonneg u]
  · unfold gExp1
    rw [hgExp0_eq, abs_mul, abs_of_pos (inv_pos.mpr hexp_pos), ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
    have hax : |-2 * gAlpha * x| = 2 * Real.sqrt gAlpha * Real.sqrt u := by
      rw [hrt, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos gAlpha_pos]
      have hsq : Real.sqrt gAlpha * Real.sqrt gAlpha = gAlpha := Real.mul_self_sqrt gAlpha_pos.le
      calc 2 * gAlpha * |x| = 2 * (Real.sqrt gAlpha * Real.sqrt gAlpha) * |x| := by rw [hsq]
        _ = 2 * Real.sqrt gAlpha * (Real.sqrt gAlpha * |x|) := by ring
    rw [hax]
    have h1 : 2 * Real.sqrt gAlpha * Real.sqrt u ≤ (34 / 100 : ℝ) * (1 + u) := by
      calc 2 * Real.sqrt gAlpha * Real.sqrt u
          ≤ 2 * (34 / 100 : ℝ) * ((1 + u) / 2) :=
            mul_le_mul (by linarith) hr_le (Real.sqrt_nonneg _) (by positivity)
        _ = (34 / 100 : ℝ) * (1 + u) := by ring
    nlinarith [sq_nonneg u]
  · unfold gExp2
    rw [hgExp0_eq, abs_mul, abs_of_pos (inv_pos.mpr hexp_pos), ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
    have hrew : 4 * gAlpha ^ 2 * x ^ 2 - 2 * gAlpha = gAlpha * (4 * u - 2) := by dsimp only [u]; ring
    rw [hrew, abs_mul, abs_of_pos gAlpha_pos]
    have hab : |4 * u - 2| ≤ 2 * (1 + u + u ^ 2 / 2) := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hc : gAlpha * 2 ≤ 25 / 100 := by rw [hα]; norm_num
    calc gAlpha * |4 * u - 2|
        ≤ gAlpha * (2 * (1 + u + u ^ 2 / 2)) := mul_le_mul_of_nonneg_left hab gAlpha_pos.le
      _ = (gAlpha * 2) * (1 + u + u ^ 2 / 2) := by ring
      _ ≤ (25 / 100 : ℝ) * Real.exp u := mul_le_mul hc hq (by nlinarith [sq_nonneg u]) (by norm_num)
  · unfold gExp3
    rw [hgExp0_eq, abs_mul, abs_of_pos (inv_pos.mpr hexp_pos), ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
    have hrew : |-8 * gAlpha ^ 3 * x ^ 3 + 12 * gAlpha ^ 2 * x| ≤
        gAlpha * Real.sqrt gAlpha * (8 * (u * Real.sqrt u) + 12 * Real.sqrt u) := by
      have hfac : -8 * gAlpha ^ 3 * x ^ 3 + 12 * gAlpha ^ 2 * x =
          gAlpha * (x * (-8 * gAlpha * u + 12 * gAlpha)) := by dsimp only [u]; ring
      rw [hfac, abs_mul, abs_mul, abs_of_pos gAlpha_pos]
      have htri : |-8 * gAlpha * u + 12 * gAlpha| ≤ 8 * gAlpha * u + 12 * gAlpha := by
        calc |-8 * gAlpha * u + 12 * gAlpha|
            ≤ |-8 * gAlpha * u| + |12 * gAlpha| := abs_add_le _ _
          _ = 8 * gAlpha * u + 12 * gAlpha := by
              rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8),
                abs_of_pos gAlpha_pos, abs_of_nonneg hu, abs_of_pos (mul_pos (by norm_num) gAlpha_pos)]
      have hsq : Real.sqrt gAlpha * Real.sqrt gAlpha = gAlpha := Real.mul_self_sqrt gAlpha_pos.le
      have hxu : |x| * gAlpha = Real.sqrt gAlpha * Real.sqrt u := by
        calc |x| * gAlpha = |x| * (Real.sqrt gAlpha * Real.sqrt gAlpha) := by rw [hsq]
          _ = Real.sqrt gAlpha * (Real.sqrt gAlpha * |x|) := by ring
          _ = Real.sqrt gAlpha * Real.sqrt u := by rw [hrt]
      calc gAlpha * (|x| * |-8 * gAlpha * u + 12 * gAlpha|)
          ≤ gAlpha * (|x| * (8 * gAlpha * u + 12 * gAlpha)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri (abs_nonneg x)) gAlpha_pos.le
        _ = gAlpha * (8 * (|x| * gAlpha) * u + 12 * (|x| * gAlpha)) := by ring
        _ = gAlpha * (8 * (Real.sqrt gAlpha * Real.sqrt u) * u + 12 * (Real.sqrt gAlpha * Real.sqrt u)) := by rw [hxu]
        _ = gAlpha * Real.sqrt gAlpha * (8 * (u * Real.sqrt u) + 12 * Real.sqrt u) := by ring
    have hcomb : 8 * (u * Real.sqrt u) + 12 * Real.sqrt u ≤ 14 * (1 + u + u ^ 2 / 2) := by
      nlinarith [sq_nonneg u]
    have hconst : gAlpha * Real.sqrt gAlpha * 14 ≤ 55 / 100 := by
      have : gAlpha * Real.sqrt gAlpha ≤ (625 / 5618 : ℝ) * (34 / 100) := by
        rw [← hα]; exact mul_le_mul_of_nonneg_left hαSq gAlpha_pos.le
      linarith
    calc |-8 * gAlpha ^ 3 * x ^ 3 + 12 * gAlpha ^ 2 * x|
        ≤ gAlpha * Real.sqrt gAlpha * (8 * (u * Real.sqrt u) + 12 * Real.sqrt u) := hrew
      _ ≤ gAlpha * Real.sqrt gAlpha * (14 * (1 + u + u ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hcomb (mul_nonneg gAlpha_pos.le (Real.sqrt_nonneg _))
      _ = (gAlpha * Real.sqrt gAlpha * 14) * (1 + u + u ^ 2 / 2) := by ring
      _ ≤ (55 / 100 : ℝ) * Real.exp u :=
          mul_le_mul hconst hq (by nlinarith [sq_nonneg u]) (by norm_num)
  · unfold gExp4
    rw [hgExp0_eq, abs_mul, abs_of_pos (inv_pos.mpr hexp_pos), ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
    have hrew : 16 * gAlpha ^ 4 * x ^ 4 - 48 * gAlpha ^ 3 * x ^ 2 + 12 * gAlpha ^ 2 =
        gAlpha ^ 2 * (16 * u ^ 2 - 48 * u + 12) := by dsimp only [u]; ring
    rw [hrew, abs_mul, abs_of_pos (sq_pos_of_pos gAlpha_pos)]
    have hab : |16 * u ^ 2 - 48 * u + 12| ≤ 48 * (1 + u + u ^ 2 / 2) :=
      abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hc : gAlpha ^ 2 * 48 ≤ 65 / 100 := by rw [hα]; norm_num
    nlinarith [sq_pos_of_pos gAlpha_pos]

end AnalyticContinued

section Taylor3

noncomputable def gSinc0 (x : ℝ) : ℝ := sincDerivR 0 x * gExp0 x
noncomputable def gSinc1 (x : ℝ) : ℝ :=
  sincDerivR 1 x * gExp0 x + sincDerivR 0 x * gExp1 x
noncomputable def gSinc2 (x : ℝ) : ℝ :=
  sincDerivR 2 x * gExp0 x + 2 * sincDerivR 1 x * gExp1 x + sincDerivR 0 x * gExp2 x
noncomputable def gSinc3 (x : ℝ) : ℝ :=
  sincDerivR 3 x * gExp0 x + 3 * sincDerivR 2 x * gExp1 x +
  3 * sincDerivR 1 x * gExp2 x + sincDerivR 0 x * gExp3 x
noncomputable def gSinc4 (x : ℝ) : ℝ :=
  sincDerivR 4 x * gExp0 x + 4 * sincDerivR 3 x * gExp1 x +
  6 * sincDerivR 2 x * gExp2 x + 4 * sincDerivR 1 x * gExp3 x + sincDerivR 0 x * gExp4 x

lemma gSinc0_eq (x : ℝ) : gSinc0 x = gaussSinc (212 / 100) x := by
  unfold gSinc0 gaussSinc gExp0
  rw [sincDerivR_zero, gAlpha_eq]
  congr 2; ring

lemma hasDerivAt_gSinc0 (x : ℝ) : HasDerivAt gSinc0 (gSinc1 x) x :=
  ((hasDerivAt_sincDerivR 0 x).mul (hasDerivAt_gExp0 x)).congr_deriv (by unfold gSinc1; ring)

lemma hasDerivAt_gSinc1 (x : ℝ) : HasDerivAt gSinc1 (gSinc2 x) x := by
  have h1 := (hasDerivAt_sincDerivR 1 x).mul (hasDerivAt_gExp0 x)
  have h2 := (hasDerivAt_sincDerivR 0 x).mul (hasDerivAt_gExp1 x)
  exact (h1.add h2).congr_deriv (by unfold gSinc2; ring)

lemma hasDerivAt_gSinc2 (x : ℝ) : HasDerivAt gSinc2 (gSinc3 x) x := by
  have h1 := (hasDerivAt_sincDerivR 2 x).mul (hasDerivAt_gExp0 x)
  have h2 := ((hasDerivAt_sincDerivR 1 x).const_mul 2).mul (hasDerivAt_gExp1 x)
  have h3 := (hasDerivAt_sincDerivR 0 x).mul (hasDerivAt_gExp2 x)
  exact ((h1.add h2).add h3).congr_deriv (by unfold gSinc3; ring)

lemma hasDerivAt_gSinc3 (x : ℝ) : HasDerivAt gSinc3 (gSinc4 x) x := by
  have h1 := (hasDerivAt_sincDerivR 3 x).mul (hasDerivAt_gExp0 x)
  have h2 := ((hasDerivAt_sincDerivR 2 x).const_mul 3).mul (hasDerivAt_gExp1 x)
  have h3 := ((hasDerivAt_sincDerivR 1 x).const_mul 3).mul (hasDerivAt_gExp2 x)
  have h4 := (hasDerivAt_sincDerivR 0 x).mul (hasDerivAt_gExp3 x)
  exact (((h1.add h2).add h3).add h4).congr_deriv (by unfold gSinc4; ring)

lemma abs_gSinc4_le (x : ℝ) : |gSinc4 x| ≤ 40 := by
  have hpi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hf0 : |sincDerivR 0 x| ≤ 1 := by simpa using abs_sincDerivR_le 0 x
  have hf1 : |sincDerivR 1 x| ≤ 158 / 100 := by
    have h := abs_sincDerivR_le 1 x; norm_num at h; linarith
  have hf2 : |sincDerivR 2 x| ≤ 331 / 100 := by
    have h := abs_sincDerivR_le 2 x; norm_num at h
    have hp2 : Real.pi ^ 2 ≤ (315 / 100 : ℝ) ^ 2 := by nlinarith
    linarith
  have hf3 : |sincDerivR 3 x| ≤ 782 / 100 := by
    have h := abs_sincDerivR_le 3 x; norm_num at h
    have hp3 : Real.pi ^ 3 ≤ (315 / 100 : ℝ) ^ 3 :=
      pow_le_pow_left₀ hpi0.le hpi.le 3
    linarith
  have hf4 : |sincDerivR 4 x| ≤ 1970 / 100 := by
    have h := abs_sincDerivR_le 4 x; norm_num at h
    have hp4 : Real.pi ^ 4 ≤ (315 / 100 : ℝ) ^ 4 :=
      pow_le_pow_left₀ hpi0.le hpi.le 4
    linarith
  obtain ⟨he0, he1, he2, he3, he4⟩ := abs_gExp_bounds x
  unfold gSinc4
  have htri : |sincDerivR 4 x * gExp0 x + 4 * sincDerivR 3 x * gExp1 x +
      6 * sincDerivR 2 x * gExp2 x + 4 * sincDerivR 1 x * gExp3 x + sincDerivR 0 x * gExp4 x| ≤
      |sincDerivR 4 x| * |gExp0 x| + 4 * |sincDerivR 3 x| * |gExp1 x| +
      6 * |sincDerivR 2 x| * |gExp2 x| + 4 * |sincDerivR 1 x| * |gExp3 x| +
      |sincDerivR 0 x| * |gExp4 x| := by
    calc _ ≤ |sincDerivR 4 x * gExp0 x + 4 * sincDerivR 3 x * gExp1 x +
              6 * sincDerivR 2 x * gExp2 x + 4 * sincDerivR 1 x * gExp3 x| +
              |sincDerivR 0 x * gExp4 x| := abs_add_le _ _
      _ ≤ |sincDerivR 4 x * gExp0 x + 4 * sincDerivR 3 x * gExp1 x +
            6 * sincDerivR 2 x * gExp2 x| + |4 * sincDerivR 1 x * gExp3 x| +
            |sincDerivR 0 x * gExp4 x| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ |sincDerivR 4 x * gExp0 x + 4 * sincDerivR 3 x * gExp1 x| +
            |6 * sincDerivR 2 x * gExp2 x| + |4 * sincDerivR 1 x * gExp3 x| +
            |sincDerivR 0 x * gExp4 x| := add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      _ ≤ |sincDerivR 4 x * gExp0 x| + |4 * sincDerivR 3 x * gExp1 x| +
            |6 * sincDerivR 2 x * gExp2 x| + |4 * sincDerivR 1 x * gExp3 x| +
            |sincDerivR 0 x * gExp4 x| := add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl
      _ = _ := by
            simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
              abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  have hm0 : |sincDerivR 4 x| * |gExp0 x| ≤ 1970 / 100 * 1 :=
    mul_le_mul hf4 he0 (abs_nonneg _) (by norm_num)
  have hm1 : |sincDerivR 3 x| * |gExp1 x| ≤ 782 / 100 * (34 / 100) :=
    mul_le_mul hf3 he1 (abs_nonneg _) (by norm_num)
  have hm2 : |sincDerivR 2 x| * |gExp2 x| ≤ 331 / 100 * (25 / 100) :=
    mul_le_mul hf2 he2 (abs_nonneg _) (by norm_num)
  have hm3 : |sincDerivR 1 x| * |gExp3 x| ≤ 158 / 100 * (55 / 100) :=
    mul_le_mul hf1 he3 (abs_nonneg _) (by norm_num)
  have hm4 : |sincDerivR 0 x| * |gExp4 x| ≤ 1 * (65 / 100) :=
    mul_le_mul hf0 he4 (abs_nonneg _) (by norm_num)
  linarith

/-- Elementary cubic Taylor remainder via 4-step monotonicity on `t ≥ 0`. -/
private lemma taylor3_nonneg {f0 f1 f2 f3 f4 : ℝ → ℝ} {M : ℝ}
    (hd0 : ∀ x, HasDerivAt f0 (f1 x) x) (hd1 : ∀ x, HasDerivAt f1 (f2 x) x)
    (hd2 : ∀ x, HasDerivAt f2 (f3 x) x) (hd3 : ∀ x, HasDerivAt f3 (f4 x) x)
    (hM : ∀ x, |f4 x| ≤ M) (x0 : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    |f0 (x0 + d) - (f0 x0 + f1 x0 * d + f2 x0 / 2 * d ^ 2 + f3 x0 / 6 * d ^ 3)| ≤
      M / 24 * d ^ 4 := by
  have step : ∀ (φ ψ : ℝ → ℝ) (C : ℝ) (k : ℕ),
      φ 0 = 0 → (∀ t, HasDerivAt φ (ψ t) t) →
      (∀ t, 0 ≤ t → |ψ t| ≤ C * t ^ k) →
      ∀ t, 0 ≤ t → |φ t| ≤ C / ((k : ℝ) + 1) * t ^ (k + 1) := by
    intro φ ψ C k hφ0 hφd hψ t ht
    have hupper : ∀ s, 0 ≤ s → φ s ≤ C / ((k : ℝ) + 1) * s ^ (k + 1) := by
      intro s hs
      set g : ℝ → ℝ := fun u => C / ((k : ℝ) + 1) * u ^ (k + 1) - φ u
      have hgD : ∀ u, HasDerivAt g (C * u ^ k - ψ u) u := by
        intro u
        have hp : HasDerivAt (fun u : ℝ => C / ((k : ℝ) + 1) * u ^ (k + 1)) (C * u ^ k) u := by
          have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
          convert (hasDerivAt_pow (k + 1) u).const_mul (C / ((k : ℝ) + 1)) using 1
          push_cast; field_simp [hk1]
        exact hp.sub (hφd u)
      have hmono : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun u _ => (hgD u).continuousAt.continuousWithinAt)
          (fun u _ => (hgD u).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            rw [interior_Ici] at hu; rw [(hgD u).deriv]
            linarith [(abs_le.mp (hψ u hu.le)).2])
      have h0s := hmono (le_refl (0 : ℝ)) hs hs
      dsimp only [g] at h0s
      rw [zero_pow (Nat.succ_ne_zero k), mul_zero, hφ0, sub_zero] at h0s
      linarith
    have hlower : ∀ s, 0 ≤ s → -(C / ((k : ℝ) + 1) * s ^ (k + 1)) ≤ φ s := by
      intro s hs
      set g : ℝ → ℝ := fun u => C / ((k : ℝ) + 1) * u ^ (k + 1) + φ u
      have hgD : ∀ u, HasDerivAt g (C * u ^ k + ψ u) u := by
        intro u
        have hp : HasDerivAt (fun u : ℝ => C / ((k : ℝ) + 1) * u ^ (k + 1)) (C * u ^ k) u := by
          have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
          exact ((hasDerivAt_pow (k + 1) u).const_mul (C / ((k : ℝ) + 1))).congr_deriv (by push_cast; field_simp [hk1])
        exact hp.add (hφd u)
      have hmono : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun u _ => (hgD u).continuousAt.continuousWithinAt)
          (fun u _ => (hgD u).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            rw [interior_Ici] at hu; rw [(hgD u).deriv]
            linarith [(abs_le.mp (hψ u hu.le)).1])
      have h0s := hmono (le_refl (0 : ℝ)) hs hs
      dsimp only [g] at h0s
      rw [zero_pow (Nat.succ_ne_zero k), mul_zero, hφ0, add_zero] at h0s
      linarith
    exact abs_le.mpr ⟨hlower t ht, hupper t ht⟩
  have hr3 : ∀ t, 0 ≤ t → |f3 (x0 + t) - f3 x0| ≤ M * t ^ 1 := by
    intro t ht
    have h := step (fun u => f3 (x0 + u) - f3 x0) (fun u => f4 (x0 + u)) M 0
      (by simp)
      (fun u => by simpa using ((hd3 (x0 + u)).comp u ((hasDerivAt_id u).const_add x0)).sub_const (f3 x0))
      (fun u _ => by simpa using hM (x0 + u)) t ht
    simpa using h
  have hr2 : ∀ t, 0 ≤ t → |f2 (x0 + t) - f2 x0 - f3 x0 * t| ≤ (M / 2) * t ^ 2 := by
    intro t ht
    have h := step (fun u => f2 (x0 + u) - f2 x0 - f3 x0 * u) (fun u => f3 (x0 + u) - f3 x0) M 1
      (by simp)
      (fun u => by
        have ha : HasDerivAt (fun v => f2 (x0 + v) - f2 x0) (f3 (x0 + u)) u := by
          simpa using ((hd2 (x0 + u)).comp u ((hasDerivAt_id u).const_add x0)).sub_const (f2 x0)
        have hb : HasDerivAt (fun v => f3 x0 * v) (f3 x0) u := by simpa using (hasDerivAt_id u).const_mul (f3 x0)
        exact ha.sub hb)
      hr3 t ht
    have hrew : M / ((1 : ℕ) + 1 : ℝ) * t ^ (1 + 1) = (M / 2) * t ^ 2 := by norm_num
    rwa [hrew] at h
  have hr1 : ∀ t, 0 ≤ t → |f1 (x0 + t) - f1 x0 - f2 x0 * t - f3 x0 / 2 * t ^ 2| ≤ (M / 6) * t ^ 3 := by
    intro t ht
    have h := step (fun u => f1 (x0 + u) - f1 x0 - f2 x0 * u - f3 x0 / 2 * u ^ 2)
      (fun u => f2 (x0 + u) - f2 x0 - f3 x0 * u) (M / 2) 2
      (by simp)
      (fun u => by
        have ha : HasDerivAt (fun v => f1 (x0 + v) - f1 x0) (f2 (x0 + u)) u := by
          simpa using ((hd1 (x0 + u)).comp u ((hasDerivAt_id u).const_add x0)).sub_const (f1 x0)
        have hb : HasDerivAt (fun v => f2 x0 * v) (f2 x0) u := by simpa using (hasDerivAt_id u).const_mul (f2 x0)
        have hc : HasDerivAt (fun v => f3 x0 / 2 * v ^ 2) (f3 x0 * u) u :=
          ((hasDerivAt_pow 2 u).const_mul (f3 x0 / 2)).congr_deriv (by ring)
        exact ((ha.sub hb).sub hc).congr_deriv (by ring))
      hr2 t ht
    have hrew : (M / 2) / ((2 : ℕ) + 1 : ℝ) * t ^ (2 + 1) = (M / 6) * t ^ 3 := by push_cast; ring
    rwa [hrew] at h
  have hr0 := step (fun u => f0 (x0 + u) - (f0 x0 + f1 x0 * u + f2 x0 / 2 * u ^ 2 + f3 x0 / 6 * u ^ 3))
    (fun u => f1 (x0 + u) - f1 x0 - f2 x0 * u - f3 x0 / 2 * u ^ 2) (M / 6) 3
    (by simp)
    (fun u => by
      have ha : HasDerivAt (fun v => f0 (x0 + v)) (f1 (x0 + u)) u := by
        simpa [Function.comp_def] using (hd0 (x0 + u)).comp u ((hasDerivAt_id u).const_add x0)
      have hb : HasDerivAt (fun v => f0 x0 + f1 x0 * v + f2 x0 / 2 * v ^ 2 + f3 x0 / 6 * v ^ 3)
          (f1 x0 + f2 x0 * u + f3 x0 / 2 * u ^ 2) u := by
        have h1 : HasDerivAt (fun v => f1 x0 * v) (f1 x0) u := by simpa using (hasDerivAt_id u).const_mul (f1 x0)
        have h2 : HasDerivAt (fun v => f2 x0 / 2 * v ^ 2) (f2 x0 * u) u :=
          ((hasDerivAt_pow 2 u).const_mul (f2 x0 / 2)).congr_deriv (by ring)
        have h3 : HasDerivAt (fun v => f3 x0 / 6 * v ^ 3) (f3 x0 / 2 * u ^ 2) u :=
          ((hasDerivAt_pow 3 u).const_mul (f3 x0 / 6)).congr_deriv (by ring)
        exact ((h1.const_add (f0 x0)).add h2).add h3
      exact (ha.sub hb).congr_deriv (by ring))
    hr1 d hd
  have hrew : (M / 6) / ((3 : ℕ) + 1 : ℝ) * d ^ (3 + 1) = M / 24 * d ^ 4 := by push_cast; ring
  rwa [hrew] at hr0

lemma gSinc_taylor3_err (x0 d : ℝ) :
    |gaussSinc (212 / 100) (x0 + d) -
      (gSinc0 x0 + gSinc1 x0 * d + gSinc2 x0 / 2 * d ^ 2 + gSinc3 x0 / 6 * d ^ 3)| ≤
      (40 / 24 : ℝ) * |d| ^ 4 := by
  rw [← gSinc0_eq]
  rcases le_or_gt 0 d with hd | hd
  · rw [abs_of_nonneg hd]
    exact taylor3_nonneg hasDerivAt_gSinc0 hasDerivAt_gSinc1 hasDerivAt_gSinc2 hasDerivAt_gSinc3
      abs_gSinc4_le x0 hd
  · have hnd : 0 ≤ -d := by linarith
    have hneg := taylor3_nonneg
      (f0 := fun u => gSinc0 (-u)) (f1 := fun u => -gSinc1 (-u))
      (f2 := fun u => gSinc2 (-u)) (f3 := fun u => -gSinc3 (-u)) (f4 := fun u => gSinc4 (-u))
      (fun u => ((hasDerivAt_gSinc0 (-u)).comp u (hasDerivAt_neg u)).congr_deriv (by ring))
      (fun u => (((hasDerivAt_gSinc1 (-u)).comp u (hasDerivAt_neg u)).neg).congr_deriv (by ring))
      (fun u => ((hasDerivAt_gSinc2 (-u)).comp u (hasDerivAt_neg u)).congr_deriv (by ring))
      (fun u => (((hasDerivAt_gSinc3 (-u)).comp u (hasDerivAt_neg u)).neg).congr_deriv (by ring))
      (fun u => abs_gSinc4_le (-u)) (-x0) hnd
    rw [abs_of_neg hd]
    have hrew : gSinc0 (-(-x0 + -d)) - (gSinc0 (- -x0) + -gSinc1 (- -x0) * -d +
        gSinc2 (- -x0) / 2 * (-d) ^ 2 + -gSinc3 (- -x0) / 6 * (-d) ^ 3) =
        gSinc0 (x0 + d) - (gSinc0 x0 + gSinc1 x0 * d + gSinc2 x0 / 2 * d ^ 2 + gSinc3 x0 / 6 * d ^ 3) := by
      have h1 : -(-x0 + -d) = x0 + d := by ring
      have h2 : - -x0 = x0 := by ring
      rw [h1, h2]; ring
    rwa [hrew] at hneg

end Taylor3

/-! ### 2. Packed `13 × 64` Cubic Q48 Lookup Table (`tabBlk0 .. tabBlk12`) -/

section PackedTab
def tabBlk0 : Nat := 0x10007afca563fb7210011533dde567960fff16997423efa8100001ce747d2e4b100087c1dd6d7e2610010f234e3934090fff0e07b148b43810000585425e8bee1000946ab6f6457f1001087a229ce0880fff05a8d63d8ea51000095df312af821000a0efab2928e510010139dca7d5150ffefd81a217d99c10000d57b17829bb1000ad49360207901000f964583774130ffef596c677061d10001171958b30f91000b96fdb34222a1000f0fbcb2feeba0ffeedece4b3411c100015aaa4a11c4b1000c55c2b159c5d1000e802c5022ae20ffee6888b0efe1d10001a01d1af1eb21000d106c78ca9041000de7c2df691400ffedf6e31ed3ee710001e75fd9c33541000dc6868fadbe51000d46b463cc5280ffed8a2390e713510002305f79e24121000e779e32316cc1000c9d3a4c071480ffed228e4d5ba7f100027b07da18c551000f2342a06855b1000beb935c37f5f0ffecc065b9887f810002c743cbcb2cf1000fc9056b51b501000b320393e3b920ffec63ea2fa35821000314fd1ad0d6310010687ac0e0c2a1000a70d41060e720ffec0d59d5599b010003641c95f3b3d100110139b6cb8d310009a852ebba3210ffebbcf07363ee210003b48a18139fb1001192dc93e98d610008d8d318178ff0ffeb72e74e30a3810004062c91e93ae100121d0117eafdb1000802ac37c09b10ffeb2f74ffc08801000458ea1463c78100129f48c132e7f10007263a71cd54a0ffeaf2cd52d0f4210004aca7db9cfe8100131959109ee671000643de439ce820ffeabd211f6d4f910005014a5a5d766100138adbcb08cfb100055bfc4f2c82e0ffea8e9e29017061000556b5462bcac10013f37f384fe77100046efd266ab900ffea676efe0565110005accba3e04f71001452f65fb8bb3100037d4d13a643b0ffea47bad95a4b810006036fd4b6ba410014a8f9417485b10002875bdf392630ffea2fa5856ed6b100065a83a3d6d0f10014f5450d22cf2100018d9c92937000ffea1f4f414115710006b1e8544cd2410015379c552202510000908538cae7b0ffea16d4a751e8f10007097eaf69fa5100156fc73e85d370ffff908e9cd6e3f0ffea164e969d67b1000761271385368100159d93ad8c9de0fffe8e3405a17830ffea1dd21daa28c10007b8c18313cec10015c0d56e6f4790fffd89f2f018de70ffea2d7067c021910008102db41188510015d9665a69c0c0fffc844ac76dae70ffea4536ac5663e10008674b1faf84910015e72678dcdd60fffb7dbc9babf860ffea652e20c59cd10008bdf91240e2c10015e9fc1c6d0670fffa76cad6dec1f0ffea8d5bec4bc2e100091416bb5bfa510015e1d3fc041c60fff96ff8f0eea710ffeabdc11e6bdaf1000969833e26d1010015cea1479fd450fff869cb226d8420ffeaf65aa7b337010009be1dc1c54a110015b05db8d8e290fff764c616820d50ffeb372154ebf971000a11c581df6841001587099f125bd0fff6616e9c270ed0ffeb8009ccc30f91000a6459df35e0a1001552abe743e040fff5604956f2c8b0ffebd1048fe63551000ab5ba703b26b1001513521f545ad0fff461da6f9b6460ffec29fdfb9cecf1000b05c711a70b110014c91074fe5fc0fff366a5446de9d0ffec8ade4eddacb1000b545ff6fafe3100147401b03a8010fff26f2c19ed5b40ffecf389b1ded811000ba165baed066100141447292f37f0fff17befcbcfb3b0ffed63e040216cb1000becb96faf7d110013aa08b9a97010fff08d6f7e8e7880ffeddbbe14f19c51000c363caf0bb50100133574aa23de80ffefa42851c052d0ffee5afb5a57e1f1000c7dd1aa45b9d10012b6bf9a66e4f0ffeec0951370c900ffeee16c5a7374e1000cc35b39bf768100122e2465cdd730ffede32df4aaa810ffef6ee1933555e1000d06bcec51add100119be40341d890ffed0c683f68fdd0fff00327cc719151000d47db165155f10011004560fdbc20ffec3cb60e21af70fff09e08303ab4b1000d869ae03816a100105b953c318000ffeb7486051bbc50fff13f486579e1d1000dc2e254e6db91000fae25f49f1c40ffeab4430dc21a80fff1e6aaacb45d61000dfc986f79a601000ef84f5c4d6a00ffe9fc541422d2d0fff293edfeedf591000e33a528a408c1000e3a6e8370e0f0ffe94d1bc6c89870fff346ce2e9623c1000e67f1838dfef1000d74e580acc9d0ffe8a6f8591b8940fff3ff040a6c61f1000e99679a2918d1000ca81b35d24ff0ffe80a43487412d0fff4bc458246ce41000ec7f2a8f64be1000bd47b114584b0ffe7775124092870fff57e45cda4e431000ef37f1a350821000afa74cc32fc60ffe6ee7157e10590fff644b593f6d3e1000f1bfa907491a1000a1a7c25c316f0ffe66fedfae9a8f0fff70f431680cc51000f4153f080fc11000935089b7a58f0ffe5fc0ba05c0a20fff7dd9a5bc06d61000f637b6aa58c3100084a951ef86030ffe593092c8ac690fff8af655c398771000f8262833eabc100075b9fc9490710ffe5351fad3aa190fff9844c308e51c1000f9dfc1a960a31000668a98bfd2480ffe4e28235a0c070fffa5bf540c65761000fb63c7403f4f100057235e0420de0ffe49b5dbe1ffbe0fffb360574a68671000fcb193c516841000478ca74308960ffe45fd907dc0520fffc122064fc0b41000fdc898f56cfb100037ceed68d3fa0ffe4301484366890fffcefe88dbaf791000fea85fcd3e94100027f2c2135edf0ffe40c2a4046bab0fffdceff80d11fd1000ff5088c7dba910001800ca277a020ffe3f42dd45c6d70fffeaf06198d18b1000ffc0cc14008310000801b858b1000ffe3e82c5795f300ffff8f9cb078d7e1000fff8f9bb03e5
def tabBlk1 : Nat := 0xfff9b59b2c89d0f0fffb4cdde700d751000533803a61aeb0fffff5abfdf7b340fff9473cf79a1a20fffb9af21736ba11000557e46d64b560ffffe0946471a560fff8da4655405e60fffbee2a91940b01000579c36280ee90ffffcaf036e514c0fff86f04a2e90cc0fffc4674ab85e2f1000598f43fa47840ffffb4c9dc2f8700fff805c5a11b0440fffca3ba17925e810005b54ece9a8aa0ffff9e2c5d58c190fff79ed73fa3d740fffd05e0e1e945010005ceab9a320c10ffff872362c91150fff73a8768c2f580fffd6ccb6f68c5910005e4e40b75d750ffff6fbb310acdd0fff6d923cb770da0fffdd8587f2184610005f7d286e2e5c0ffff5800a516f960fff67af9a51228b0fffe48632e6384a10006075289883b80ffff4001302d2db0fff620558a3a1f80fffebcc2ff5bbd1100061340c5fc2e20ffff27cad3375790fff5c9832f7c0940ffff354be2485c1100061b7b41126740ffff0f6c19ba1520fff576cd319a2a30ffffb1ce4147ebf100061fe16e3ddc00fffef6f41452dd00fff5287cddbcb241000032170ec5a711000620544b89d740fffede7252c568a0fff4ded9f9ae47410000b5efd68366a100061cb67d152a80fffec5f6dd9a2f20fff49a2a8c4de63100013d1ed13fa391000614ec67fa9d70fffead922f5011f0fff45ab2a66012710001c766faf41041000608dc4c91c7e0fffe95552d23afe0fff420b42be99cf1000254882ba753f10005f86e5ff3a670fffe7d511f6f2680fff3ec6e9e3e76d10002e43f32ca77a10005e38ce4ae6c80fffe6597a9a55c30fff3be1ee6ef138100037645f51894310005ca2442945b40fffe4e3ac1ec3d90fff395ff23bec74100040a538ced54010005ac231d91b750fffe374ca859ab70fff3744673cd59310004a01c6d04df310005897a6b765b60fffe20dfddd722b0fff35928c61da5f1000537528595d0910005621d889fd840fffe0b071ab076f0fff344d6a9a2b5610005cfa56bb3dca1000536024b719620fffdf5d544d24240fff3377d1efc05f1000668c282e7e9a1000505211688fda0fffde15d65bcf6c0fff331456c0911610007025528e86f610004cf74e99c5030fffdcdb2a031c400fff33254f17b2a8100079c06e35b1e41000494fb70f38880fffdbae8259ec810fff33acd028bce910008357f8f86fa01000455b5136b5a30fffda9112b504380fff34acabefc60910008ce6593dc5521000411a4fef337e0fffd9840df6cc610fff36266ef82fad10009665e133663510003c8d133781ea0fffd888a5dc285a0fff381b5e4c69dd10009fd0d21b8785100037b428c2ed250fffd7a00a46c46b0fff3a8c7590b7b61000a9215fb2772c100032904c7312970fffd6cb688547150fff3d7a654ae77c1000b251b3a9e57810002d2268b630a80fffd60bea99d1ed0fff40e59158d3711000bb5bf137bb361000276b96c94ca50fffd562b67f414a0fff44ce0f9762e51000c43a38b6406d1000216d1edd9b220fffd4d0ed6d9cb00fff4933a6bba32b1000cce6ab53440b10001b287820a99f0fffd457ab1e2be80fff4e15cd5f6ef41000d55b6ecbe2671000149f48a6dacf0fffd3f8050fa6b60fff5373a942f7961000dd92b13277f110000dd36537da570fffd3b309caf6870fff594c0ec45f901000e586acbc3e1a100006c6d0fcc09c0fffd389c02902e50fff5f9d808e6ff81000ed31ab94035d0fffff7bbd0fb3850fffd37d269a024c0fff66662f7f4ba81000f48e0baf639f0ffff7f487ece5bd0fffd38e326ec9c20fff6da3fac7db001000fb9642a3dc7a0ffff033bcc4eaf90fffd3bdcf2495bd0fff75547044821310010244e17911400fffe83c12b06d1a0fffd40cddb3c70c0fff7d74cd0f894c1001089498758c8f0fffe0106bc5635c0fffd47c33e20de50fff8601fe4d75d310010e803ae3498e0fffd7b3d40e029f0fffd50c9b987cc90fff8ef8a23363e910011402c2c94cf40fffcf298061b3450fffd5bed23dfbae0fff985509474973100119175497962e0fffc674cd206f1d0fffd693881692b00fffa21337d9dafb10011db942c2b3420fffbd993cd0ff780fffd78b5fa801ac0fffac2ee7b9a107100121e4114c46460fffb49a76a2a8f90fffd8a6ed24183d0fffb6a38a1e9f19100125937935d1bd0fffab7c44d2e8720fffd9e6b5d93f290fffc16c49cdc171100128c36bdb298f0fffa24292f7f8f70fffdb4b2fa9a17b0fffcc840d731a4d10012b701631f0fe0fff98f16c30f0900fffdcd4c08960ae0fffd7e57a31cb9b10012d95e3eb9a6a0fff8f8cf93c553b0fffde83be043bb80fffe38af6684eb010012f3182776c940fff86197e7620400fffe0586ccb0d3f0fffef6eaca7a0b91001303fe3e221940fff7c9b59be39530fffe2530049812c0ffffb8a8edbb0b0100130be4190c6770fff73170048863d0fffe4739a445d8c100007d859a34284100130aa1ed497200fff6990fc57be110fffe6ba4a80b60f1000145197d552ef100130014b55a8660fff600deae440e30fffe9270e745ca2100020efa631e0c710012ec1e5524b080fff5692793045ef0fffebb9d0ffdc7310002dabb73bdacb10012cea5bb12bf20fff4d23624ac2680fffee726a32473a10003a7ed739ccfb10012a796fe452720fff43c56c827a980ffff1509f17172110004761f05ac5c51001276e379b3a660fff3a7d66cabd7b0ffff454218e61831000544dcefcca9d100123c81e4267910fff31502613589e0ffff77c902f90db1000613b2612146310011f86e64eeff90fff284282955e860ffffac97636d5ce10006e2293a22ee010011aaaaa549d280fff1f59551665930ffffe3a4b7d78ae
def tabBlk2 : Nat := 0x1000271b6c97c2b210001e7aeec0e8b10fffe029d3d0f5ba1000003f3136c19310002a11ad59552810001c93d984ba070fffdf3d80fd89e9100000c067a00b6810002d00227b30fe10001a8965ad9e7e0fffde60f48cc6d5100001453026307710002fe46f60b7781000185bfee8e8c50fffdd9547d7b3b3100001cd497bd4f1100032bc2e5a3f7a1000160c2d733c860fffdcdb9067f878100002586df58b7f10003584f23467db1000139a967c26e70fffdc34df11c876100002e6539adddf1000383c47d6f47610001107fc76a1170fffdba23f0afc0f10000376ac3af3ae10003adfb7f24c3f10000e553f55c7c70fffdb24b4fff508100004092584e16910003d6cc8ba9dd210000b835cb51dcb0fffdabd3e26ee8f1000049d6923a73b10003fe0ffaf9ef8100008936febbc500fffda6ccf525f04100005331cdde4a310004239e36fcbcf10000586b209dffa0fffda345403167d100005c9e2b9434e10004474fd95fa721000025e79c04fdb0fffda14ad7ac91f10000661592198dd1000468fdca009300fffff1c3b3129a10fffda0eb1cfb863100006f91b13bc831000488815dd5f290ffffbc187a9ad570fffda232b0231c310000790c04c0a8c10004a5b4763e9aa0ffff8500d44b2d80fffda52d6149c2310000827dd788d0910004c071a0a34040ffff4c9967583620fffda9e6226cfe0100008be046ebdf610004d8943652bd40ffff130097ae27f0fffdb066f95773110000952c464d42c10004edf87c818f10fffed8567ba230f0fffdb8b8f1e35fe100009e5aa2e897d10005007bc4546580fffe9cbcd0237080fffdc2e4109592710000a76407d456c100050ffc8add0ac0fffe6056eb6bad60fffdceef459cd5a10000b04102394cd100051c5a98f073a0fffe2349ae310020fffddce06041d6b10000b8ea05bd3c910005257722bc5ea0fffde5bb735adea0fffdecbc02d371e10000c157711ec8c100052b34e70292f0fffda7d3fe3e2720fffdfe85971b3d510000c9819300a20100052d784ddf8e40fffd69bc676506a0fffe123f436608210000d160aee1be5100052c2787024470fffd2b9f07e8cd10fffe27e9e02bd6e10000d8ed024033110005272aa73a7a50fffceda763650380fffe3f84ee62b1910000e01ec9e41d8100051e6bc54340e0fffcb002108c5220fffe590e8e8757f10000e6ee474fd791000511d715af2bd0fffc72dca0690400fffe74837866a7010000ed53c6528c810005015b05dc0210fffc366584543150fffe91def3b227f10000f347a2ba14710004ece855d3eb80fffbfacbf2afd230fffeb11ad169e1d10000f8c24e20d6e10004d47231026ee0fffbc03fca7133d0fffed22f662523c10000fdbc55d44b210004b7ee45a40420fffb86f1758a7830fffef513854388210001022e68d0880100049754dad77ed0fffb4f11ca42f840ffff19bc7d0efc51000106115dcd3041000472a0e5392fe0fffb18d1eb8f8280ffff401e13d710d10001095e3957e731000449d019f04dc0fffae463287c8fc0ffff682a860d4ca100010c0e33f8585100041ce30017f990fffab1f6dabd9a50ffff91d28569a6e100010e1ac059bfb10003ebdd006e1350fffa81be4475d1d0ffffbd05391daee100010f7d9175c5210003b6c4733305a0fffa53ea6d4f61d0ffffe9b03f1c423100011030a0bc638100037da2ac26b630fffa28abfef779a1000017bfae7b04810001102e34347f4100034084048fe960fffa0033211627610000471e1af2185100010f70e490bc110002ff77e33c96c0fff9daaf54d9f471000077b4997dd92100010df3a33410710002ba90c26af500fff9b84f502ff9b10000a96ac625982100010bb1c02189a1000271e4338c5a20fff99940d8c1de110000dc26cae991a1000108a6efd2a6610002258ae0d47a60fff97db09ed3dba100010fcd67d98401000104cf50efa9610001d5a08c890c10fff965ca181d809100014441fc547dc10001002771e53e41000182440e076440fff951b75ab866610001796691719f810000faac5652ce3100012b974c773c70fff941a0f8408f010001af1be590b5010000f45b7c4ce0510000d1bf37237d90fff935add94276b10001e5417910a6910000ed32e16eebf1000074e3bb73a3b0fff92e03191333a100021bb59c28e4f10000e53107b809a10000152fb8821350fff92ac3e22f34d1000252557de20d010000dc54fa2dfec0ffffb2d0f04d86c0fff92c114b3c5131000288fd3c291af10000d29e51422fc0ffff4df7f68594d0fff9320a34cbe4810002bf87f4f7a0610000c80d36f419a0fffee6d81cf42f20fff93ccb27f9aa210002f5cfd88a89610000bca26aad0ae0fffe7da75d87e000fff94c6e3603e6f100032bae3ca018c10000b05f44d0f0c0fffe129e42047b20fff9610ad8f93791000360fbb0b4de810000a345ba002b60fffda5f7c961e270fff97ab5d5980b410003959013368cc1000095585e067f40fffd37f14ae27360fff999811e7b69410003c942a7a2ad110000869a66736020fffcc8ca56eca270fff9bd7bb8b023710003fbea2d8660210000770facd7fb50fffc58c495b53ac0fff9e6b1a1ccff4100042d5cf85379b1000066bcb0a79450fffbe823a3c9a550fffa152bb7a7b49100045d7107fe7851000055a698b6f690fffb772cec8b8530fffa48efa1bfdb4100048bfc22580e91000043d33457f440fffb062782b0d850fffa81ffbc7806310004b8d3ed142b6100003148fc0e1e80fffa955bf6dda7d0fffac05b063459a10004e3ce086fb32100001e0f11da1fb0fffa25142c6e2440fffb03fd0e74e28100050cc02a65639100000a2d41195aa
def tabBlk3 : Nat := 0xffff3d13ebd1a800ffff3f9904586b810000afba65023350fffffea392d6c310ffff2a85cf81d270ffff492b62b8e2710000b597e7d8ac70fffffbd8d4b6c020ffff17f785e74f20ffff539c79a911910000bb255cdb5d00fffff8f73e551730ffff057774848900ffff5eebf558f0310000c05bcf21da30fffff6001dd3c770fffef3146e5c8900ffff6b18d29d36810000c5344f1c3a70fffff2f4dd1f9460fffee0ddab88f870ffff782159ff3b410000c9a7f821f330ffffefd701cf9350fffecee2c03abbc0ffff86031b354ce10000cdaff6269a60ffffeca82cee3030fffebd3393282780ffff94bae90a74510000d1458b912c80ffffe96a1aab19b0fffeabe0536c66f0ffffa444d5bc6ae10000d46217323fb0ffffe61ea1f590f0fffe9af96ddc3cf0ffffb49c2fd65b310000d6ff1a5558b0ffffe2c7b3fea8a0fffe8a8f81d4df30ffffc5bb7f8ed1a10000d9163ee960f0ffffdf675ba30f80fffe7ab3558a3fb0ffffd79c84af03510000daa15dbc0c40ffffdbffbcbc1180fffe6b75c9daabf0ffffea38350950610000db9a84c3ca90ffffd89313578d20fffe5ce7cdae3ea0fffffd86bb8499d10000dbfbfd73b6a0ffffd523b2d6aab0fffe4f1a50e931410000117f77c1b5010000dbc05314c430ffffd1b404f33890fffe421e36f8ab0100002618fe5feb710000dae2591f4a60ffffce4688aba000fffe36044902382100003b4919e51a010000d95d318fddc0ffffcaddd1157b30fffe2add27be9ea100005104cc4d9b110000d72c53324d80ffffc77c8416ea90fffe20b93d094ba1000067405147bc910000d44b8fdd7500ffffc4255906d9e0fffe17a8ad2e16b100007def211e10e10000d0b71a9a7890ffffc0db17347e00fffe0fbb47ff95f100009503f45371d10000cc6b8db1eaa0ffffbda0945667e0fffe090079c0b4710000ac70c7f30ee10000c765f09941e0ffffba78b2e1a050fffe03873becafa10000c426e2965d610000c1a3bdbaf8e0ffffb766604956c0fffdff5e05e90ad10000dc16da2238e10000bb22e813a140ffffb46c9327c3c0fffdfc92bdad6b910000f4309a3bf4a10000b3e1e09e2f90ffffb18e4950f6f0fffdfb32a86daf8100010c636b768de10000abdf9b89bd30ffffaece85d05eb0fffdfb4a5b52dee10001249dfb3799210000a31b953301a0ffffac304ed1ef90fffdfce5ac4fecf100013cce6452e9b100009995d6dbc860ffffa9b6ab77e7f0fffe000fa31f7711000154e2385b57e100008f4efb1ab420ffffa764a19e4370fffe04d26a77f07100016cc689a669810000844831fdae30ffffa53d338d0800fffe0b374183d28100018467f5fffd210000788344d976b0ffffa3435d9aacd0fffe13466dab939100019bb2b20a772100006c0299c0e300ffffa17a13bff290fffe1d072cbf3b110001b292954746a100005ec9369e75e0ffff9fe43f1e97a0fffe287fa78d7bb10001c8f326c2f4b1000050dac3eb2240ffff9e84bb7c69d0fffe35b4e4f63e710001debfaa5f47410000423b8efd3180ffff9d5e54b44bd0fffe44aabd867f810001f3e32eb55c11000032f08bea7400ffff9c73c41ed640fffe5563cfab4ab1000208489b88f761000022ff56f917b0ffff9bc7adf45120fffe67e17489834100021bdac0c5a0510000126e359ab7c0ffff9b5c9ea9d4b0fffe7c23b587f52100022e8465fd7f610000014416ed76a0ffff9b35084b6fe0fffe92294298f331000240305a6153f0ffffef8893bf36e0ffff9b533fd54560fffea9ef69508011000250c9852837b0ffffdd43ee0f4eb0ffff9bb97a8d9d50fffec3720cd3a9610002603af65d4de0ffffca7f100b5ef0ffff9c69cb61f900fffedeab9ead5e0100026e6ff808e550ffffb7438a8447a0ffff9d6620494230fffefb951894998100027b541faa03b0ffffa39b92d88a40ffff9eb03fad3aa0ffff1a25f72f4461000286d35ff4c620ffff8f920051c450ffffa049c5dd5b50ffff3a5435dca251000290da1ac97c10ffff7b3248f34c30ffffa234228d5ac0ffff5c144b9192a1000299553357e4b0ffff66887db85b40ffffa470966199a0ffff7f5928d049310002a03220617cd0ffff51a1464099c0ffffa700308bb950ffffa41436c477b10002a55efe8d5f10ffff3c89dbea4890ffffa9e3cc79a500ffffca35578c29210002a8caa2bfcd60ffff27500459b380ffffad1c0f995770fffff1aae7b4cd310002aa64ac671e00ffff12020b6e08e0ffffb0a96733a84100001a61c0f323710002aa1d97af7160fffefcaebca423f0ffffb48c06606a81000044453e1bdd010002a7e6cf8e4a10fffee7655be85090ffffb8c3e416220100006f3f4061e8c10002a3b2bf96df30fffed2359dd88520ffffbd50b95791e100009b3835de715100029d74e587cd60fffebd2f9f790970ffffc231ff815d710000c81721659ee100029521e2829d00fffea863dd5dff40ffffc766eeb9ee610000f5c1a3aa30e100028aaf8bdd78a0fffe93e32a4cba90ffffccee7c85c5510001241c05b0fe4100027e14fb7f58c0fffe7fbea55858b0ffffd2c75a8250a10001530944945de100026f4a9fb6e600fffe6c07af7d7fa0ffffd8eff54953410001826b1e96674100025e4a4a7c5760fffe58cfe0c1b100ffffdf66737ed7910001b222217fe1f100024b0f400ea720fffe4628fcdb15a0ffffe628b50b95010001e20dba489e010002359644dc97a0fffe3424e7662600ffffed3452859d310002120c4604d04100021dddaaaa3160fffe22d597af0ec0fffff4869cc90d01000241fb2411e741000203e55ce39db0fffe124d0c1529a0fffffc1c9cc265c
def tabBlk4 : Nat := 0x100002f6e8ddf9f210000418b77fef2e0ffffcc3555c99cd1000000668db128b10000358c62b11c4100003f2dabe79b00ffffca32404ad19100000139c4d469f100003bbdb1ffdb5100003c8600cceab0ffffc843400cf31100000214e0e82411000041fe3575398100003993a65fbea0ffffc66aa76b8b91000002f78cf4c7f1000048497039c4910000365600e5a690ffffc4aace73ffa1000003e16aad685100004e9ab0b25041000032ccabbcbdc0ffffc3061136cb41000004d2125c4931000054ed127acc3100002ef77bc934c0ffffc17ece04f7b1000005c912d6525100005b3b809f588100002ad681c9a400ffffc017639a8781000006c5f175b17100006180b813e6210000266a0c8f3aa0ffffbed22f36aef1000007c82a1bf8a1000067b74a6a78c1000021b2ab16d980ffffbdb18aa2c521000008cf2f3bfda100006dd9a0c7eb0100001cb12e802c20ffffbcb7ca28f251000009da69ebbec1000073e1ff16dbf100001766abdfd330ffffbbe73a7bb79100000ae939fe8bd1000079ca877831e1000011d47de9b930ffffbb421e8f820100000bfaf627ad2100007f8d3df0642100000bfc4670b3d0ffffbacaad6794c100000d0eec25be01000085240c507ec1000005dfefb89e30ffffba830fd7a9b100000e2460f6ea8100008a88c6599540ffffff81ad9826f0ffffba6d5e3bc13100000f3a91163b1100008fb52e191a80fffff8e3fe679da0ffffba8b9e27ad4100001050b0c211c1000094a2f87c5310fffff209abba2010ffffbadfc00ffb3100001165ec4bf7510000994bd218d7c0ffffeaf5cade9d30ffffbb6b9cedf2f1000012796871cee100009da96427dbb0ffffe3abbd263ee0ffffbc30f3e076d10000138a42c080710000a1b559b1a9c0ffffdc2f2fede900ffffbd3167cba2a100001497920023610000a56964e68a80ffffd4841c689a80ffffbe6e7cf91951000015a066a9a9310000a8bf44a20580ffffccaec728a2e0ffffbfe996bb0361000016a3cb6602e10000abb0ca152e40ffffc4b3bf65c2b0ffffc1a3f513ce51000017a0c596b1110000ae37de946fc0ffffbc97ddfe77f0ffffc39eb264cd810000189655e7a8a10000b04e89850ac0ffffb4604432e2b0ffffc5dac125e9810000198378ea6ae10000b1eef6663f30ffffac125a17dda0ffffc858e9a8960100001a6727ba29610000b3137af1dbc0ffffa3b3ccc11800ffffcb19c7e852d100001b4058a8c4110000b3b69d4fb910ffff9b4a8c213280ffffce1dc96b030100001c0dfff465710000b3d31a576b70ffff92dcc89f18b0ffffd1652b336e0100001ccf10857b210000b363ebdb43e0ffff8a70f06008a0ffffd4eff7c842c100001d827cb4bae10000b2644ef78640ffff820dac45f8c0ffffd8be0551f91100001e273718df910000b0cfca608b40ffff79b9dca24790ffffdccef3d1eea100001ebc335bbcb10000aea234aa5a60ffff717c959ce3f0ffffe1222b751cf100001f4067163eb10000abd7ba841e50ffff695d1b505d10ffffe5b6db04c2c100001fb2cab2e5b10000a86ce4e1b280ffff6162dd9b8ee0ffffea8bf67756f1000020125a563dc10000a45e9f0d6870ffff599573a9e430ffffefa035a414710000205e16ccceb100009faa3c9c0560ffff51fc97337060fffff4f2131b660100002095067df4e100009a4d7f3ce370ffff4aa01f766a70fffffa7fcb266c51000020b636630ae1000094469c600bb0ffff4387fbebdc31000000475aefcd11000020c0bb02430100008d9442ac1250ffff3cbc2eb9a361000006467fd7e881000020b3b16c87d1000086359f3d72d0ffff3644c6e42da100000c7ab6f682110000208e403db14100007e2a62a92880ffff3029da42a211000012e13ccbd2f10000204f989e550100007572c5bc3eb0ffff2a737f387781000019770d22e83100001ff6f74670c100006c0f8df21c60ffff2529c637c20100002038e327133100001f83a580255100006202119b5cb0ffff2054b30fcab10000272339ae192100001ef4fa29b3210000574c3baf1550ffff1bfc360bd10100002e324bb8afd100001e4a5ab5e17100004bf08f408910ffff182824e61c8100003562152ab5f100001d833c29f56100003ff22a935f30ffff14e03393ccd100003cae53bc732100001c9f241855c100003354c9c8a070ffff122becee1d0100004412882606a100001b9da996f6310000261cc91ee450ffff1012ab3e128100004b89f78605a100001a7e76309e810000184f26c04ab0ffff0e9b90afd1a10000530fad0421310000194146d01f61000009f184191660ffff0dcd7fb311a100005a9e7bb080f1000017e5eca483f0fffffb0a26b1fa40ffff0daf134e66d10000623100a052410000166c4dfd4b00ffffeb9ff8896ff0ffff0e46976b51c1000069c1a547de91000014d4671db370ffffdbba87e7b890ffff0f9a01213ac10000714aa21249210000131e4b0624e0ffffcb6206a978d0ffff11aee705b171000078c60136e4c10000114a2432bde0ffffba9f48fd3860ffff148a798878110000802da1cbdc5100000f58354e1290ffffa97bc39068f0ffff18317b620d110000877b3b15b58100000d48d9d72620ffff98018928fb10ffff1ca83a1b898100008ea86012fef100000b1c86b9ae40ffff863b47a8ee90ffff21f286b6cea1000095ae83434261000008d3cad7b060ffff74344479b9c0ffff2813ae7e17b100009c86faa81cb10000066f4f838f00ffff61f8585dd400ffff2f0e74021c910000a32b03ff2431000003efd8e9a010ffff4f93eaa72740ffff36e5084e03510000a993c9330b210000015646686d2
def tabBlk5 : Nat := 0xfffff78c4e4ec380ffffed818a79eb0100000cbb55ff5220ffffffe6d38fd820fffff5e890de99a0ffffedf0c20daa7100000d4d99eb3d00ffffffb2c08774c0fffff43a1542e650ffffee73e7e0498100000ddc14b78260ffffff7c6bcc7a90fffff281cdac0220ffffef0b7741e06100000e6624fd5950ffffff43e5c4ecc0fffff0c0bf7730f0ffffefb7dfb52d9100000eeb25aa1420ffffff094163e120ffffeef8031dbfb0fffff0798409ce4100000f6a6e6122e0fffffecc94376d90ffffed28c41243d0fffff150b977ac9100000fe353e53fc0fffffe8df6750030ffffeb54408b5b40fffff23dc6bc7cc1000010552888b840fffffe4d83040350ffffe97bc93b5870fffff340e33c2b61000010bf3ca4bf70fffffe0b5786b370ffffe7a0c0f44d40fffff45a362524a100001120df17ae10fffffdc794610920ffffe5c49c37f8b0fffff589d59963a1000011795dca0dd0fffffd825cbd9cb0ffffe3e8e0b32550fffff6cfc5dd3d31000011c8063a45a0fffffd3bd6906800ffffe20f24a41640fffff82bf88cdfa10000120c260eb5f0fffffcf42a974d60ffffe0390e2bb0e0fffff99e4bd984d1000012450bae0a70fffffcab845848b0ffffde6852891f00fffffb2689cf57110000127206dd8050fffffc62121d33c0ffffdc9eb53fb980fffffcc467a50c81000012926964d700fffffc1804ed05e0ffffdade07271b40fffffe7785163ef1000012a587b79a40fffffbcd90827930ffffd928256550d10000003f6bc98541000012aab9a36a60fffffb82eb400060ffffd77ef8532b610000021b8ec356a1000012a15b02e1f0fffffb384e20f9e0ffffd5e4724ad3c10000040b49e6bc3100001288cc74ad90fffffaedf4a80f60ffffd45a8e60cd910000060de184d5510000126074166330fffffaa41ccab0e0ffffd2e34f07b2610000082281fc2fe100001227be429f50fffffa5b06d99dd0ffffd180bc9f020100000a483f68f191000011de1e51e410fffffa12f5667010ffffd034e3ed7bf100000c7e1566cb01000011830f5db110fffff9cc2d261ef0ffffcf01d4878eb100000ec2e6e5a6610000111615054100fffff986f4d071f0ffffcde99f228011000011157e11fd5100001096bc335400fffff94394fc5ec0ffffccee53d50ad1000013748c51b911000010049be465b0fffff90257f94eb0ffffcc12004646a1000015deaa56766100000f5f55eca6f0fffff8c389a54b80ffffcb56adcbc6c1000018525845fbe100000ea697bd0db0fffff88777401620ffffcabe5f77f64100001acdfdf9a72100000dda1b26c560fffff84e6f3b2c10ffffca4b1019cff100001d4feb55862100000cf9a71c45d0fffff818c106c370ffffc9feb02f2a4100001fd658b7c5f100000c05106f5090fffff7e6bcdbc8a0ffffc9db23cae6110000225f67810fd100000afc3a8b0f00fffff7b8b382eb80ffffc9e240706931000024e922b65e01000009df18298880fffff78ef618cd30ffffca15cae5e531000027717fbcbf71000008adac03a240fffff769d5cf62a0ffffca7774ff0061000029f65f2f6f3100000768097ad7d0fffff749a3aca370ffffcb08db61904100002c758dd091f10000060e553bd8a0fffff72eb0469fe0ffffcbcb834629d100002eecc594d4e1000004a0c5d93460fffff7194b7d1bb0ffffccc0d836601100003159aeca15d10000031fa45d3e00fffff709c430d030ffffcdea29ca9f51000033b9e15925110000018b4cd24d30fffff70067f878f0ffffcf48a969a6710000360ae62298b0ffffffe42ec085b0fffff6fd82d3d480ffffd0dd680bb1210000384a387692a0fffffe2acda04bc0fffff7015edcc4d0ffffd2a95403775100003a7547a73fd0fffffc5fc1408fa0fffff70c43f6bcf0ffffd4ad36cf35e100003c8978b5bd20fffffa83b6201b00fffff71e777cb010ffffd6e9b2f402d100003e842818f490fffff8976db90f40fffff7383bedb660ffffd95f41e5baa100004062ab9de9a0fffff69bbebdc6c0fffff759d098a0d0ffffdc0e31fde191000042225460cea0fffff49195464f90fffff7837146b7f0ffffdef6a483da81000043c070de21e0fffff279f2edbdd0fffff7b555e5e530ffffe2188bc8dd710000453a4f1af500fffff055eede9700fffff7efb23287f0ffffe573a95a1d810000468d3ee360f0ffffee26b5cda210fffff832b5613c50ffffe9078c4b8ff1000047b6941e0f80ffffebed89e26ed0fffff87e89c8dad0ffffecd38f9dc8a1000048b3a933a390ffffe9abc28cf050fffff8d3548cfb70fffff0d6d8c15e2100004981e188abf0ffffe762cc479180fffff931354949a0fffff510563a442100004a1eac08b040ffffe51428453460fffff99845bdf780fffff97ebe6586a100004a8785c0c9d0ffffe2c16c0a9980fffffa08997da220fffffe208e63c5e100004ab9fc881d90ffffe06c40f2baa0fffffa823d9cfa71000002f4092aca3100004ab3b1b46fd0ffffde16639daf00fffffb0538648731000007f736c078f100004a725cd8ef10ffffdbc1a349c1c0fffffb918904d70100000d27e3a163c1000049f3ce8d3830ffffd96fe1166ef0fffffc27274d7a7100001283a0551a0100004935f33a7b30ffffd7230f310f60fffffcc603671e1100001807c1324d1100004836d5ec8f20ffffd4dd2feb0920fffffd6e05911f4100001db15e54c361000046f4a324abd0ffffd2a054b96ff0fffffe1f0de2f5310000237d53c6f9010000456dabab6750ffffd06e9d1e10e0fffffed8f411c8b10000296841e131c1000043a0675f81e0ffffce4a3579f960ffffff9b873a947
def tabBlk6 : Nat := 0x1000000ecb3a2cf310000043feb7c1970fffffd6c2dc73af100000005169db5d100000146b0c05b0100000432bac11640fffffd4a605e59110000000fa9a49551000001a43c699e51000004213caf3d60fffffd290d9435910000001ac2f753e10000020532032c210000040b476ec5f0fffffd08587c0b31000000266065bf910000026968039651000003f0b2fcaa40fffffce86570a741000000327f30c5b1000002d0afdb0351000003d159666570fffffcc95a04d5610000003f1c0572b10000033ad5de4601000003ad1706c1f0fffffcab5cf1e9110000004c32f834c1000003a7a135b61100000383cac38bc0fffffc8e96045cd100000059bf80678100000416d3d0082100000355564bf9b0fffffc732e0680f100000067bc7431d1000004882a596251000003219e579ab0fffffc594ea934b1000000762404bbe1000004fb5c36eb11000002e88ae59390fffffc41226aa6a100000084efbac721000005701b870bb1000002aa077bf6c0fffffc2ad47b1ae1000000941873aea1000005e61526a151000002660366fa90fffffc16909fb661000000a3965ed8a10000065cf0bb52610000021c71f7d330fffffc0483135201000000b360fba0b1000006d450c33de1000001cd4ac2f0b0fffffbf4d8655991000000c36f17c2610000074bd2aa36810000017889dd5f90fffffbe7bd56bb41000000d3b6ce4cb1000007c30ee4b8f10000011e30190840fffffbdd5eb4f161000000e42d8724f1000008399910c8c1000000be433f8800fffffbd5e9332eb1000000f4c7f72221000008af001cdc5100000058ce4b5b50fffffbd18941bb11000001057a20c64100000922ce74fc20ffffffede19f1000fffffbd06ae38e610000011637559e71000009948a363530ffffff7d933a33d0fffffbd2b9823a8100000126f2384fd100000a03b56879d0ffffff07feebb3f0fffffbd89fc03801000001379cbf57e100000a6fce3f07c0fffffe8d46815de0fffffbe24749ab31000001482838870100000ad84f5f6450fffffe0d91f434f0fffffbefd8a3b9b100000158854d3a7100000b3cb02efa60fffffd890f914bc0fffffc017afa8a9100000168a4075bf100000b9c652760b0fffffcfff41ed280fffffc1753ee0f610000017873d72be100000bf6e0314760fffffc727afd0a00fffffc31875db46100000187e399da5100000c4b910606b0fffffbe0e642cba0fffffc5037331af100000196e1a0f33100000c99e597c1d0fffffb4b7ed55760fffffc73832c0231000001a55bbaa1b100000ce14a800980fffffab2947b18e0fffffc9b88a38561000001b33f3accc100000d212b74e300fffffa167de91640fffffcc8625ad921000001c07905106100000d58f3c41160fffff97798cabd80fffffcfa2841b391000001ccf597941100000d880ed476a0fffff8d649c3c510fffffd30ef3e8d41000001d8a116c06100000dade8ad5b60fffff832fc6bd880fffffd6cc8f6ec71000001e36759d37100000dc9ee836290fffff78e2343cb90fffffdadc397ebd1000001ed33f8539100000ddb8f4ae8b0fffff6e837a41110fffffdf3e99f3321000001f5f2585f5100000de23c4f83e0fffff641b9a43610fffffe3f41a49741000001fd8dbdd87100000ddd69d053c0fffff59b2ffb2600fffffe8fce249b9100000203f15a661100000dcc8fa0c5c0fffff4f527d7ffd0fffffee58d4c0ee100000209085e4ba100000daf29cd6d30fffff45034b34930ffffff4078c4ff610000020cbe0a0e1100000d84b94482e0fffff3acf0185150ffffffa0858545110000020efdc0e24100000d4cc4819a40fffff30bf96699a100000005a39ee0110000020fb31bddd100000d06d83c1150fffff26df58b21a10000006fbe126ce10000020ec9fde26100000cb28817b7c0fffff1d38eb17761000000debaa3ee310000020c2ea83a6100000c4f6f572270fffff13d73ec75610000015279b2303100000207cdcfdd8100000bdd318f19f0fffff0ac58d69df1000001cad61107010000020194b3522100000b5b7b5a8830fffff020f52a091100000247a4e6ac31000001f971311f9100000aca030e45a0ffffef9c044fe3d1000002c8b58c7e71000001ef51dec3f100000a28896c1d30ffffef1e44e785b10000034dd17366e1000001e32620208100000976da5457d0ffffeea878452a81000003d6bc0c2781000001d4de3f4bd1000008b4cd751b90ffffee3b61e865510000046332b3d481000001c46b84bae1000007e246f6e2e0ffffedd7c6ea6c51000004f2eca4bb31000001b1c04fafe1000006ff38254bf0ffffed7e6d6463f1000005859aebf6610000019cd02edb610000060ba0137b50ffffed301bcdd9c10000061ae863efc1000001858ff91df1000005078c3b4870ffffeced9853aa01000006b279b40c410000016bf5e65561000003f319166720ffffecb7a82791510000074bed55be510000014ff9a82041000002ce72b0bd60ffffec8f0ec8b991000007e6db9f3851000001319482829100000199d53312f0ffffec748d45971100000882d6d3f54100000110c1645361000000558d654660ffffec68e17777f10000091f6b3b4bf1000000ed7cff5ca0ffffff01f9273150ffffec6cc5383001000009bc1f3d3e21000000c7c5e01440fffffd9f87df6640ffffec80ed9255e100000a587385af810000009f9c84d540fffffc2ebadef200ffffeca609ec909100000af3e32e2f910000007503747ec0fffffab025b94c80ffffecdcc3307d8100000b8de3ee7ab100000047ff545e90fffff9246e8fa630ffffed25baedc32100000c25e653d3a10000001896fd4c2
def tabBlk7 : Nat := 0xffffffffb09e5610ffffff35f92de8510000006d2a7cdd10ffffffff28d31540fffffff06ac594c0ffffff3657b245b10000007379b38b50fffffffd6789b8e0ffffffe04eb0b070ffffff377284718100000079c30b9180fffffffb8d0d48e0ffffffcf5f10c350ffffff3953a0013100000080007a7d30fffffff999813a40ffffffbd9f865ca0ffffff3c04daaa51000000862ba68f70fffffff78d21caa0ffffffab14ab6ae0ffffff3f8fd8cd310000008c3de81920fffffff568453b20ffffff97c41cbf40ffffff43fe018af100000092304b3520fffffff32b5d0470ffffff83b4831a70ffffff4958726c1100000097fb91e310fffffff0d6f70430ffffff6eed9bb330ffffff4fa7f29d710000009d98368760ffffffee6bbe9fb0ffffff5978402830ffffff56f4e5cab1000000a2fe6ed1f0ffffffebea7ddd80ffffff435e6dcbc0ffffff5f473e9cc1000000a8262f1060ffffffe9541e7120ffffff2cab4c3a80ffffff68a670e501000000ad072ded10ffffffe6a9aab9a0ffffff156b332b30ffffff7319637e71000000b198e89e10ffffffe3ec4eafa0fffffefdabaf6950ffffff7ea661ed81000000b5d2a78670ffffffe11d58c240fffffee57b86e7e0ffffff8b530dc9c1000000b9ab834b00ffffffde3e3aa060fffffecceabbdd70ffffff99244ffc61000000bd1a6a5c90ffffffdb5089ec90fffffeb40a8ed8a0ffffffa81e49df81000000c01626f900ffffffd85600da20fffffe9aed7fbc90ffffffb844464b01000000c29565a370ffffffd5507eb100fffffe81a74d9650ffffffc998aa9c61000000c48ebc1430ffffffd242083740fffffe684cf53a70ffffffdc1ce7c7d1000000c5f8b0a050ffffffcf2cc7fd40fffffe4ef4ae9ca0ffffffefd16b8171000000c6c9c21880ffffffcc130e8bc0fffffe35b5e8d23100000004b5918e91000000c6f8701dc0ffffffc8f7527180fffffe1ca944b0d10000001ac7954ef1000000c67b43eae0ffffffc5dc302e90fffffe03e88dfd310000003204838f11000000c548d990b0ffffffc2c469fba0fffffdeb8eb31b710000004a682cb571000000c357e9a230ffffffbfb2e76b40fffffdd3b7bb369100000063ed175c81000000c09f534d90ffffffbcaab4e3f0fffffdbc80bad2b10000007e8c736c81000000bd1626de70ffffffb9af02f0f0fffffda607c6c0f10000009a3e0dc7b1000000b8b3b0a560ffffffb6c32567e0fffffd906be56bf1000000b6f8449d81000000b36f843f10ffffffb3ea926260fffffd7bccfe7411000000d4affc77c1000000ad41883650ffffffb128e109a0fffffd684bc896c1000000f358961731000000a62201fa40ffffffae81c83300fffffd5609b5d9b100000112e3e533410000009e09a22230ffffffabf91ccbf0fffffd4528ddf811000001334228326100000094f190f800ffffffa992d01440fffffd35cbe70e01000001546200efd10000008ad37b3fe0ffffffa752eda610fffffd2815ec834100000176306ea3b10000007fa99f3620ffffffa53d9949c0fffffd1c2a6434f10000019898c902d1000000736ed9b890ffffffa3570c95f0fffffd122d01e211000001bb84bcab01000000661eb391b0ffffffa1a3945a70fffffd0a4198dfc1000001dedc48f05100000057b56edb50ffffffa0278dd5a0fffffd048bfc1b310000020285bf20910000004830146cb0ffffff9ee763b4a0fffffd012fdc73310000022665c35021000000378c8148a0ffffff9de78add30fffffd0050a573210000024a5f4ec50100000025c973feb0ffffff9d2c7f0280fffffd0211587d310000026e53b411f100000012e699f260ffffff9cbabf0420fffffd06946672d10000029222a4f500fffffffee49c7a50ffffff9c96c918a0fffffd0dfb87eca1000002b5aa3a0b10ffffffe9c52dc9a0ffffff9cc516c3a0fffffd18679415c1000002d8c6fc6870ffffffd38b1593b0ffffff9d4a189930fffffd25f8564131000002fb53f12780ffffffbc3a3d5b70ffffff9e2a31cf10fffffd36cc6250910000031d2aa6fb40ffffffa3d7bc5e70ffffff9f69b39d50fffffd4b00e808910000033e2345d3c0ffffff8a69e30ab0ffffffa10cd87050fffffd62b1856ec10000035e14a0a000ffffff6ff845ef70ffffffa317beee30fffffd7df81851c10000037cd4493960ffffff548bc816a0ffffffa58e64d120fffffd9cec8f1d310000039a36a68050ffffff382ea4b6f0ffffffa874a199e0fffffdbfa4b91dc1000003b60f0cb2f0ffffff1aec782b70ffffffabce211d10fffffde634165c91000003d02fd80340fffffefcd2481ff0ffffffaf9e5deda0fffffe10aba73a51000003e86a897010fffffeddee8adf80ffffffb3e89ba900fffffe3f19bbf6a1000003fe8fe5e420fffffebe512db310ffffffb8afe12770fffffe7189c44fa100000412701799e0fffffe9e0b9a3df0ffffffbdf6f294e0fffffea8041f6b4100000423dad1c2a0fffffe7d30bac660ffffffc3c04b76c0fffffee28dec3a51000004329f766bc0fffffe5bd4fd5770ffffffca0e18a2a0ffffff2128da8a410000043e8d3e9bc0fffffe3a0e55aba0ffffffd0e2322b00ffffff63d2fcfb510000044773649cf0fffffe17f43dccf0ffffffd83e1546e0ffffffaa869c10d10000044d21506a70fffffdf59fb55a90ffffffe022de3940fffffff53a0a97010000044f66c630d0fffffdd32b3f62d0ffffffe891423f2100000043df7b96710000044e1416d040fffffdb0b2dec0e0fffffff1898987e10000009664da12a100000448fa524d80fffffd8e5410ee70fffffffb0b89409
def tabBlk8 : Nat := 0xfffffffa15ef0f010000001e3378c040fffffff14fb18f31000000001ce80040fffffffc1e9b22110000001e6e630c20fffffff05d19dab100000000598dcc40fffffffe4cfe3c110000001e900354d0ffffffef690ece11000000009a01213100000000a16040810000001e96933670ffffffee7461d0e100000000de462e61000000031be7d2710000001e8049b3d0ffffffed7ff2890100000001265dc10100000005bc9819610000001e4b5cd2d0ffffffec8caee9610000000172450b3100000008834e86b10000001df6035380ffffffeb9b93330100000001c1f56a710000000b6fc09f110000001d7e7681e0ffffffeaada9e8110000000215642f010000000e8179c9510000001ce2f42260ffffffe9c40bafa1000000026c82627100000011b7d925b10000001c21c07810ffffffe8dfdf2a2100000002c73c8fd100000015120f70c10000001b392864b0ffffffe80258b4d100000003257a8c41000000188f1cf4010000001a2783a1e0ffffffe72cba1c2100000003871f40510000001c2dcf87d100000018eb371290ffffffe660523b9100000003ec0873010000001fecc0a9610000001782b72bb0ffffffe59e7c8ad100000004540e96b100000023ca53a7e100000015ec8a73c0ffffffe4e8a0978100000004bf04978100000027c4b3ece100000014274c1730ffffffe440316a11000000052cb7ac110000002bd9d361c10000001231ae90f0ffffffe3a6acd621000000059cef2931000000300768f771000000100a7e6580ffffffe31d9ab541000000060f6c57e1000000344aef52910000000db0a4ee80ffffffe2a68c0b610000000683ea4f4100000038a1a3a0a10000000b232b35a0ffffffe2431a14d100000006fa1dd1910000003d0884987100000008613cdc50ffffffe1f4e53d110000000771b52d61000000417c51ab71000000056a2b0e60ffffffe1bd93fe8100000007ea58231100000045f98a69c1000000023d6f7d00ffffffe19ed1aa110000000863a7cf110000004a7c6e1d50fffffffedaaf6010ffffffe19a4d16f100000008dd3e98e10000004f00fba070fffffffb41be7a70ffffffe1b1b73a910000000956b028110000005382f17220fffffff772a21f40ffffffe1e6c1a7e100000009cf895ea100000057fdce0cd0fffffff36d943420ffffffe23b1cf7110000000a475059810000005c6cd08280ffffffef33062e40ffffffe2b07714c10000000abd84784100000060caf96240ffffffeac3a40610ffffffe3487979f10000000b319e6ae100000065130be990ffffffe620571e70ffffffe404c74c110000000ba3104781000000693f8f8620ffffffe14a491c10ffffffe4e6fb66510000000c1145a7b10000006d4ad1a9e0ffffffdc42e6a850ffffffe5f0a64c610000000c7ba3cd61000000712ee7f500ffffffd70be21c70ffffffe7234c07d10000000ce189d0e100000074e5b2b8a0ffffffd1a73610c0ffffffe88061efe10000000d4250d6d10000007868dfd4a0ffffffcc1727cb70ffffffea094c5e310000000d9d4c4fd10000007bb1edf310ffffffc65e498af0ffffffebbf5c4f810000000df1ca40e10000007eba302340ffffffc07f7ca720ffffffeda3ccf3c10000000e3f139601000000817ad1d6c0ffffffba7df384e0ffffffefb7c12d110000000e846c7df100000083ecdb4100ffffffb45d335810fffffff1fc4100610000000ec114d1210000008609361c40ffffffae2115ada0fffffff47236f8810000000ef44881b100000087c8b2d340ffffffa7cdc9bb50fffffff71a6d7e010000000f1d40171100000089240e1160ffffffa167d56de0fffffff9f58c25810000000f3b3133e10000008a13f6b910ffffff9af4163310fffffffd0414f6c10000000f4d4f26910000008a91144070ffffff9477c178f1000000004661ae310000000f52cb85110000008a940d7330ffffff8df864df3100000003bca0fc010000000f4ad6d3a10000008a158f9980ffffff877be614310000000766d3c3310000000f34a13661000000890e5601b0ffffff8108825ab10000000b44ca5a510000000f0f5b2e31000000877731eaf0ffffff7aa4cdb2110000000f5621d2410000000eda366001000000854912cf40ffffff7457b19df1000000139a4145110000000e946667c1000000827d0f0800ffffff6e286b87b10000001810572fb10000000e3d21b5410000007f0c6ccc00ffffff681e8ab6a10000001cb756daf10000000dd3a273e10000007af0ab8080ffffff6241edd9b1000000218df5d5e10000000d57277c8100000076238d5a60ffffff5c9ac020310000002692a986210000000cc6f55151000000709f2149b0ffffff573175dc810000002bc3a4d0d10000000c225723210000006a5dcd2920ffffff520ec8ae81000000311ed5e0910000000b689fdff1000000635a582c80ffffff4d3bb3327100000036a1e40c110000000a992b4a110000005b8ff585a0ffffff48c16c30e10000003c4a2de10100000009b35f175100000052fa4f39b0ffffff44a9614dd10000004214c757c100000008b6ac18210000004995911d40ffffff40fd31358100000047fe78333100000007a28f64a10000003f5e73ef90ffffff3dc6a543a10000004e03ba91d100000006769391010000003452488ac0ffffff3b0faaa5b10000005420b9b341000000053251e631000000286f031fc0ffffff38e24af6010000005a5150f6d100000003d5739fa10000001bb3467280ffffff3748a4508100000060910b1791000000025fb32c610000000e1e6f0c00ffffff364ce0e06100000066db21a98100000000d0dd72b
def tabBlk9 : Nat := 0x1000000015f78ca40fffffffc5f898931000000019a1c7e20fffffffffcda3db10000000129a50dc0fffffffc504dd30100000001b75ecf40fffffffff6376fb100000000eebd8dc0fffffffc43b65f6100000001d51095b0ffffffffef1eb28100000000aea300a0fffffffc3a00da5100000001f31bb9a0ffffffffe78e73d10000000069395e90fffffffc336c54210000000211683030ffffffffdf857d81000000001e683980fffffffc30391811000000022fdbf100ffffffffd702fdd0ffffffffce1b1670fffffffc30a87f41000000024e5aed10ffffffffce068ef0ffffffff7841c900fffffffc34fcbf41000000026cc706e0ffffffffc4903f80ffffffff1cd0d0b0fffffffc3d78b3c1000000028b000ca0ffffffffbaa09ac0fffffffebbc1b730fffffffc4a5fa4e100000002a8e3b3b0ffffffffb038b0d0fffffffe55137010fffffffc5bf5081100000002c64d9670ffffffffa55a1f60fffffffde8cab8b0fffffffc727c3d0100000002e31733a0ffffffff9a0719c0fffffffd76f27930fffffffc8e3845c100000002ff17f060ffffffff8e427180fffffffcff9c2490fffffffcaf6b7ae1000000031a251c10ffffffff820f9ee0fffffffc82e01900fffffffcd6573a31000000033411f720ffffffff7572c8f0fffffffc00ddff00fffffffd033b91c1000000034cafbc00ffffffff6870cde0fffffffb79bd2720fffffffd3656e6510000000363cdab30ffffffff5b0f4ac0fffffffaedace600fffffffd6fe594e100000003793919d0ffffffff4d54a3c0fffffffa5ce4edf0fffffffdb02190c1000000038cbd8380ffffffff3f480b40fffffff9c7a5a5f0fffffffdf741fd01000000039e249f50ffffffff30f18950fffffff92e387ca0fffffffe457ac1f100000003ad3677c0ffffffff225a0290fffffff890f03810fffffffe9afc1f1100000003b9b98690ffffffff138b3e90fffffff7f0294030fffffffef7f238d100000003c372d370ffffffff048fedf0fffffff74c49e450ffffffff5c84a3f100000003ca261710fffffffef573aff0fffffff6a5c29b10ffffffffc8d5ec8100000003cd95e110fffffffee6431730fffffff5fd0e3b81000000003d031b2100000003cd83c2b0fffffffed70bae10fffffff552b22ed100000000b923371100000003c9b07c50fffffffec7dbfaa0fffffff4a73e9af1000000013d46c65100000003c1dc3010fffffffeb8c380e0fffffff3fb4e840100000001c9774c1100000003b5c69760fffffffea9d2c580fffffff34f87e4a1000000025db6c59100000003a52f3d60fffffffe9b1b4e80fffffff2a49bbcb100000002f9ff2641000000038fd5bd30fffffffe8cafa3c0fffffff1fb4614d1000000039e41d35100000003757a0410fffffffe7ea34e40fffffff1544df731000000044a671f910000000355dc9820fffffffe710ad5f0fffffff0b0855bd100000004fe4dc7910000000330bee2e0fffffffe63fbbf40fffffff010c9084100000005b9ca6f410000000305e38010fffffffe578c8680ffffffef760061f1000000067ca7218100000002d50e9030fffffffe4bd49ac0ffffffeee11d32310000000746a2d191000000029e060fa0fffffffe40ec56e0ffffffee531b5ba1000000081770e0b10000000260923100fffffffe36ecf980ffffffedcd00803100000008eeb8a651000000021c7dbbe0fffffffe2df09b90ffffffed4fdb96d100000009cc14fe1100000001d1966ea0fffffffe261224f0ffffffecdcc470f10000000aaf13da41000000017fad6420fffffffe1f6d3ff0ffffffec74db2e810000000b9735dcf10000000126977cb0fffffffe1a1e4b20ffffffec1947a0310000000c83edf80100000000c62dca20fffffffe16424950ffffffebcb3897b10000000d74a114b1000000005e4dfe90fffffffe13f6cfd0ffffffeb8be325610000000e68a5c420ffffffffeedade00fffffffe1359f360ffffffeb5c81c2c10000000f5f43f980ffffffff77bcb240fffffffe148a3290ffffffeb3e5369910000001057b4ce30fffffffef8e1c0c0fffffffe17a65f20ffffffeb329a97a100000011512251d0fffffffe723ec230fffffffe1ccd84e0ffffffeb3a9c3e91000000124aa76650fffffffde3cf5b70fffffffe241ecf40ffffffeb579e9fc100000013434fa910fffffffd4d969750fffffffe2db96c30ffffffeb8ae81411000000143a176ae0fffffffcaf9f60e0fffffffe39bc6e20ffffffebd5bdbff1000000152debb600fffffffc09fcfde0fffffffe4846ab20ffffffec39623341000000161daa6530fffffffb5ccb8870fffffffe59769ac0ffffffecb713f6010000001708224b30fffffffaa8306850fffffffe6d6a3190ffffffed500c00f100000017ec136c10fffffff9ec5ac9e0fffffffe843ebb40ffffffee057c23d100000018c82f4990fffffff9298413b0fffffffe9e10b280ffffffeed88d58e1000000199b194300fffffff85ff05910fffffffebafb9720ffffffefca5e06310000001a636709b0fffffff78feec980fffffffedb19c2b0fffffff0dc002e610000001b1fa12aa0fffffff6b9da1bc0fffffffefe843ae0fffffff20e7790310000001bce43ae50fffffff5de18f4c0ffffffff25528300fffffff362b7b7910000001c6dbecf90fffffff4fd1e48f0ffffffff4f9a6b20fffffff4d9a1ff510000001cfc77c9e0fffffff41769b750ffffffff7d6fde80fffffff6740386710000001d78c9bfb0fffffff32d87de30ffffffffaee4afb0fffffff8329319010000001de106b9d0fffffff24012a7e0ffffffffe40864a
def tabBlk10 : Nat := 0xffffffffced17111000000005975c1d0ffffffffdbd4ee51000000000046f1e0ffffffffd3112e41000000005baaf690ffffffffd90049710000000000dd4180ffffffffd7d82101000000005daa08a0ffffffffd61acf4100000000017f0600ffffffffdd2b97e1000000005f6c8160ffffffffd3264a7100000000022c7f20ffffffffe310ae710000000060ebabe0ffffffffd024baa10000000002e5e510ffffffffe98c43710000000062209710ffffffffcd1855b10000000003ab67c0fffffffff0a2ef110000000063041920ffffffffca038a4100000000047d2da0fffffffff858f83100000000638ed320ffffffffc6e900e100000000055b53110000000000b249910000000063b934b0ffffffffc3cb9df1000000000645e9610000000009b2668100000000637b8100ffffffffc0ae832100000000073cf5d100000000135c5ef10000000062cdd390ffffffffbd9510710000000008407071000000001db2c3a10000000061a82650ffffffffba82e5e100000000095043910000000028b799610000000060025760ffffffffb77be3c1000000000a6c4a6100000000346c4ca1000000005dd43060ffffffffb4842c01000000000b9450110000000040d1a401000000005b156d90ffffffffb1a02261000000000cc80ed1000000004de7b3610000000057bdc610ffffffffaed46ce1000000000e072e91000000005badce110000000053c4f470ffffffffac25f3c1000000000f514471000000006a227981000000004f22c050ffffffffa999e1410000000010a5d1210000000079435f210000000049cf0810ffffffffa735a121000000001204405100000000890d3ec10000000043c1cb60ffffffffa4fedf8100000000136be77100000000997be0e1000000003cf33700ffffffffa2fb88010000000014dc04c100000000aa8a089100000000355bb010ffffffffa131c3f1000000001653be7100000000bc316611000000002cf3e130ffffffff9fa7f8710000000017d2216100000000ce6a89510000000023b4c740ffffffff9e64c401000000001956209100000000e12cd4b1000000001997bf80ffffffff9d6efbd1000000001ade940100000000f46e7041000000000e9695e0ffffffff9ccda871000000001c6a38110000000108243d610000000002ab9410ffffffff9c880221000000001df7ac81000000011c41caa0fffffffff5d190f0ffffffff9ca56ca1000000001f8573f10000000130b948b0ffffffffe8040120ffffffff9d2d7291000000002111f30100000001457b7fd0ffffffffd93f0710ffffffff9e27c06100000000229b7001000000015a77c5b0ffffffffc97f84b0ffffffff9f9c1e510000000024201241000000016f9bf4b0ffffffffb8c32cb0ffffffffa1926a6100000000259de1d10000000184d46410ffffffffa7089490ffffffffa4129191000000002712c721000000019a0be0f0ffffffff944f46e0ffffffffa724887100000000287c8ad100000001af2ba890ffffffff8097d610ffffffffaad042f10000000029d8d5d100000001c41b6430ffffffff6be3ef10ffffffffaf1dac61000000002b25312100000001d8c12630ffffffff56366c60ffffffffb4149dc1000000002c5f066100000001ed016880ffffffff3f936940ffffffffb9bcd461000000002d839fe10000000200bf0d00ffffffff280054d0ffffffffc01de771000000002e9029410000000213db5fb0ffffffff0f840520ffffffffc73f3d31000000002f81b0410000000226361a90fffffffef626ca00ffffffffcf27ff1100000000305525710000000237ad6b60fffffffedbf28010ffffffffd7df0e310000000031075d3100000002481dfc40fffffffec0f2a2c0ffffffffe16af6110000000031951131000000025762fd70fffffffea5345e80ffffffffebd1dfe10000000031fae1810000000265563250fffffffe88c6a200fffffffff719844100000000323556810000000271d00060fffffffe6bba2f310000000003471d31000000003240e2c1000000027ca78100fffffffe4e21ab0100000000105f5701000000003219e4c10000000285b295e0fffffffe3011aca1000000001e6641410000000031bca9c1000000028cc60010fffffffe11a0cb81000000002d5f3ec10000000031256fe10000000291b579c0fffffffdf2e7ac41000000003d4cf5610000000030506971000000029453d3d0fffffffdd4010c71000000004e313d81000000002f39bf710000000294731530fffffffdb509ccb100000000600d1121000000002ddd95710000000291e49e40fffffffd9620f9510000000072e07a71000000002c380cc1000000028c794f20fffffffd7767d1310000000086aa82a1000000002a4548b1000000028401b100fffffffd5901cb11000000009b691fe1000000002801728100000002784e22e0fffffffd3b14986100000000b11923f1000000002568bdd100000002692f09f0fffffffd1dc8260100000000c7b629e10000000022776d510000000256750490fffffffd01469b3100000000df3a84b1000000001f29d801000000023ff12140fffffffce5bc552100000000f79f2d01000000001b7c6e1100000002257518a0fffffffccb57e0c10000000110dbb00100000000176bbeb10000000206d38ae0fffffffcb249f111000000012ae61dc10000000012f47df100000001e3e04050fffffffc9ac552e10000000145b2f851000000000e138a7100000001bc706d80fffffffc84fedd6100000001613523010000000008c5f45100000001905af9e0fffffffc712d5f61000000017d5dd2b1000000000309034
def tabBlk11 : Nat := 0x10000000004eb66a0fffffffff916ce410000000002932330fffffffffffaf5310000000004abdde0fffffffff8dd38010000000002cb5510fffffffffff038e100000000046168f0fffffffff8a6dd210000000003054710ffffffffffe4984100000000040b7050fffffffff8744431000000000340dd40ffffffffffd80c710000000003a95d80fffffffff845fb0100000000037df750ffffffffffca8f5100000000033a9b70fffffffff81c96310000000003bc7080ffffffffffbc1af10000000002be9780fffffffff7f8b1710000000003fc1f40ffffffffffacaa31000000000234c250fffffffff7daef4100000000043cd510ffffffffff9c389100000000019c90a0fffffffff7c3f8b100000000047e5e30ffffffffff8ac2610000000000f57c70fffffffff7b47d410000000004c08190ffffffffff7844d100000000003f05c0fffffffff7ad32910000000005030080ffffffffff64bde0ffffffffff78b430fffffffff7aed42100000000054596a0ffffffffff502cb0fffffffffea21790fffffffff7ba22e1000000000587f970ffffffffff3a9170fffffffffdbac970fffffffff7cfe4b10000000005c9d890ffffffffff23ed90fffffffffcc26e70fffffffff7f0e43100000000060add30ffffffffff0c43d0fffffffffbb8b740fffffffff81defd100000000064aaa30fffffffffef39840fffffffffa9d6250fffffffff857d971000000000688dbe0fffffffffed9f0a0fffffffff9703d20fffffffff89f75d10000000006c50810fffffffffebf5420fffffffff8312580fffffffff8f59b810000000006febdc0fffffffffea3cba0fffffffff6e00b60fffffffff95b22610000000007358550fffffffffe876210fffffffff57cf260fffffffff9d0e271000000000768e060fffffffffe6a2410fffffffff407f2f0fffffffffa57b34100000000079849b0fffffffffe4c2050fffffffff2813c70fffffffffaf06a910000000007c33570fffffffffe2d67c0fffffffff0e91690fffffffffb9bdb510000000007e91110fffffffffe0e0d60ffffffffef3fe2f0fffffffffc5ad4b100000000080943a0fffffffffdee26c0ffffffffed861ee0fffffffffd2e20510000000008232da0fffffffffdcdcbb0ffffffffebbc6520fffffffffe1681a10000000008362960fffffffffdad1690ffffffffe9e36f40ffffffffff14b3d10000000008418b50fffffffffd8c2480ffffffffe7fc179100000000002968c1000000000844a220fffffffffd6b1540ffffffffe6075ad1000000000155473100000000083eb700fffffffffd4a0b70ffffffffe4065961000000000298e95100000000082f0e40fffffffffd292c90ffffffffe1fa59710000000003f4dad1000000000814e790fffffffffd08a100ffffffffdfe4c80100000000056997410000000007ef7e80fffffffffce89450ffffffffddc73ac10000000006f788010000000007be0af0fffffffffcc93510ffffffffdba3711100000000089f02b100000000077fc1e0fffffffffcaab510ffffffffd97b55f1000000000a6046b1000000000733d600fffffffffc8d4930ffffffffd7510091000000000c3b7b910000000006d97840fffffffffc7129a0ffffffffd526b5f1000000000e30ae8100000000066fd8f0fffffffffc5691d0ffffffffd2fee9d100000000103fd0910000000005f62830fffffffffc3dc050ffffffffd0dc3f61000000001268b42100000000056b9730fffffffffc26f710ffffffffcec18a210000000014ab0ad10000000004cf5910fffffffffc127b20ffffffffccb1cea10000000017066341000000000420a3d0fffffffffc0094e0ffffffffcab042a100000000197a26c100000000035eb1b0fffffffffbf18fb0ffffffffc8c04d81000000001c0596b1000000000288c240fffffffffbe5ba00ffffffffc6e58831000000001ea7cac100000000019e1b90fffffffffbdd6540ffffffffc523bd0100000000215fae1100000000009e0bc0fffffffffbd8e5b0ffffffffc37ee72100000000242bfd30ffffffffff87ea40fffffffffbd89250ffffffffc1fb321100000000270b43e0fffffffffe5b1950fffffffffbdcc4a0ffffffffc09cf8810000000029fbdaa0fffffffffd1707d0fffffffffbe5d880ffffffffbf68c341000000002cfbe490fffffffffbbb3270fffffffffbf42c10ffffffffbe6347810000000030094d70fffffffffa4725d0fffffffffc081f30ffffffffbd916501000000003321c780fffffffff8ba8010fffffffffc2213b0ffffffffbcf82401000000003642c970fffffffff714f290fffffffffc426c70ffffffffbc9cb2710000000039698ce0fffffffff5564420fffffffffc698d90ffffffffbc846141000000003c930c40fffffffff37e5280fffffffffc97dc00ffffffffbcb4a0d1000000003fbc0180fffffffff18d14c0fffffffffccdbcc0ffffffffbd32fd810000000042e0e4c0ffffffffef829d30fffffffffd0b9500ffffffffbe051b810000000045fdeac0ffffffffed5f1b70fffffffffd51c940ffffffffbf30b21100000000490f0440ffffffffeb22de50fffffffffda0bd20ffffffffc0bb86d1000000004c0fdd10ffffffffe8ce5670fffffffffdf8d2b0ffffffffc2ab6851000000004efbdb70ffffffffe6621810fffffffffe5a6a00ffffffffc50628110000000051ce1fd0ffffffffe3dedd50fffffffffec5e090ffffffffc7d194410000000054818500ffffffffe1458860ffffffffff3b9090ffffffffcb1370f1000000005710a030ffffffffde9725c0ffffffffffbbd06
def tabBlk12 : Nat := 0xffffffffffa114e100000000006d8700ffffffffffda2ca100000000000049f0ffffffffffa39ff1000000000071eb70ffffffffffd6aec1000000000000e830ffffffffffa6dac10000000000762d40ffffffffffd30e4100000000000194b0ffffffffffaad17100000000007a4400ffffffffffcf4c610000000000024ff0ffffffffffaf909100000000007e2680ffffffffffcb6a910000000000031a70ffffffffffb524b1000000000081cb10ffffffffffc76aa1000000000003f4c0ffffffffffbb9a810000000000852780ffffffffffc34ea1000000000004df40ffffffffffc2fec100000000008830e0ffffffffffbf1901000000000005da70ffffffffffcb5e4100000000008adbb0ffffffffffbacc91000000000006e6a0ffffffffffd4c5b100000000008d1bf0ffffffffffb66c610000000000080420ffffffffffdf41a100000000008ee4e0ffffffffffb1fc110000000000093350ffffffffffeade710000000000902940ffffffffffad7f7100000000000a7450fffffffffff7a851000000000090db50ffffffffffa8fb0100000000000bc761000000000005aae1000000000090ec90ffffffffffa4737100000000000d2c81000000000014f1710000000000904e30ffffffffff9fee0100000000000ea3c100000000002586d100000000008ef0c0ffffffffff9b70810000000000102d01000000000037750100000000008cc430ffffffffff970121000000000011c82100000000004ac561000000000089b840ffffffffff92a69100000000001374e100000000005f8061000000000085bc00ffffffffff8e682100000000001532d1000000000075ad81000000000080be60ffffffffff8a4d81000000000017017100000000008d533100000000007aade0ffffffffff865f11000000000018e0210000000000a6767100000000007378a0ffffffffff82a5b100000000001ace310000000000c11b2100000000006b0cc0ffffffffff7f2ad100000000001ccaa10000000000dd43810000000000615810ffffffffff7bf85100000000001ed4810000000000faf0110000000000564860ffffffffff7918e1000000000020ea7100000000011a1fb1000000000049cb80ffffffffff7697a10000000000230b3100000000013acf3100000000003bcf60ffffffffff748031000000000025353100000000015cf95100000000002c4220ffffffffff72ded10000000000276691000000000180967100000000001b1230ffffffffff71c0610000000000299d810000000001a59ca10000000000082e60ffffffffff71324100000000002bd7d10000000001cbff40fffffffffff38610ffffffffff71423100000000002e13210000000001f3aef0ffffffffffdd0940ffffffffff71fec10000000000304ce100000000021c9960ffffffffffc4a8c0ffffffffff7376b10000000000328231000000000246a940ffffffffffaa5650ffffffffff75b961000000000034b011000000000271c5b0ffffffffff8e04b0ffffffffff78d6a1000000000036d34100000000029dd2c0ffffffffff6fa800ffffffffff7cde81000000000038e8310000000002cab090ffffffffff4f35b0ffffffffff81e1b100000000003aeb010000000002f83ba0ffffffffff2ca4c0ffffffffff87f0d100000000003cd7b10000000003264c80ffffffffff07ee00ffffffffff8f1d1100000000003eaa01000000000354b7b0fffffffffee10c20ffffffffff9777c10000000000405d410000000003834d60fffffffffeb7fc20ffffffffffa11221000000000041ec910000000003b1d980fffffffffe8cbd10ffffffffffabfdd100000000004352e10000000003e02360fffffffffe5f50c0ffffffffffb84c210000000000448ad100000000040dedd0fffffffffe2fbbc0ffffffffffc60e810000000000458e9100000000043af6d0fffffffffdfe0580ffffffffffd556110000000000465851000000000466f7b0fffffffffdca38b0ffffffffffe633c1000000000046e1c1000000000491a4a0fffffffffd946390fffffffffff8b7f100000000004724810000000004baad10fffffffffd5c97d100000000000cf2c100000000004719c10000000004e1bb60fffffffffd22eb41000000000022f381000000000046ba9100000000050674e0fffffffffce777a100000000003ac8d1000000000045ffb100000000052879e0fffffffffcaa5b210000000000548071000000000044e1c100000000054765b0fffffffffc6bb89100000000007027310000000000435921000000000562cea0fffffffffc2bb7a100000000008dc8910000000000415de100000000057a4610fffffffffbea84f10000000000ad6ee100000000003ee82100000000058d58d0fffffffffba852a10000000000cf22f100000000003befb100000000059b8eb0fffffffffb6558110000000000f2ebd10000000000386c410000000005a46b60fffffffffb21d2a1000000000118cee100000000003455810000000005a76e10fffffffffade0571000000000140cf6100000000002fa3010000000005a411e0fffffffffa9a39d100000000016aee8100000000002a4c31000000000599ce60fffffffffa56bf610000000001972af100000000002448c10000000005881770fffffffffa13ec410000000001c580d100000000001d901100000000056e5e00fffffffff9d21d310000000001f5e97100000000001619f100000000054c1060fffffffff991b5c10000000002285b4100000000000dde110000000005209a70fffffffff953205100000000025cc941000000000004d47

@[inline] def getTabBlk : Nat → Nat
  | 0 => tabBlk0 | 1 => tabBlk1 | 2 => tabBlk2 | 3 => tabBlk3
  | 4 => tabBlk4 | 5 => tabBlk5 | 6 => tabBlk6 | 7 => tabBlk7
  | 8 => tabBlk8 | 9 => tabBlk9 | 10 => tabBlk10 | 11 => tabBlk11
  | _ => tabBlk12

def TAB_MASK64 : Nat := (1 <<< 64) - 1
def MASK256 : Nat := (1 <<< 256) - 1

/-- Evaluate one `256`-bit packed cubic Q48 cell at biased Q48 offset `dN48` (`|d| ≤ 1/128`). -/
@[inline] def evalTabEntryQ48 (entry dN48 : Nat) : Nat :=
  let c0 := Nat.land entry TAB_MASK64
  let c1 := Nat.land (Nat.shiftRight entry 64) TAB_MASK64
  let c2 := Nat.land (Nat.shiftRight entry 128) TAB_MASK64
  let c3 := Nat.land (Nat.shiftRight entry 192) TAB_MASK64
  let h2 := n48Add c2 (n48Mul dN48 c3)
  let h1 := n48Add c1 (n48Mul dN48 h2)
  n48Add c0 (n48Mul dN48 h1)

/-- Evaluate `gaussSinc (212/100)` at `x = k + (subIdx + 1/2)/64 + d` via `tabBlk_k`. -/
@[inline] def evalGaussSincCellQ48 (k subIdx dN48 : Nat) : Nat :=
  evalTabEntryQ48 (Nat.land (Nat.shiftRight (getTabBlk k) (Nat.mul subIdx 256)) MASK256) dN48

/-- Fast on-the-fly 26-point (`R_s = 13`) Gaussian-sinc weight vector at fractional offset
    `uFrac48 ∈ [0, 2^48)`. Computes `subIdx` and `dN48` ONCE for the 13 positive taps
    (`j = 0..12`, `x = (12 - j) + uFrac`) and ONCE for the 13 negative taps
    (`j = 13..25`, `|x| = (j - 13) + (1 - uFrac)`). -/
def evalWeights26Q48 (uFrac48 : Nat) : List Nat :=
  let subPos := Nat.shiftRight uFrac48 42
  let remPos := Nat.land uFrac48 ((1 <<< 42) - 1)
  let dPos := Nat.sub (Nat.add B48 remPos) (1 <<< 41)
  let posW :=
    [ evalGaussSincCellQ48 12 subPos dPos, evalGaussSincCellQ48 11 subPos dPos,
      evalGaussSincCellQ48 10 subPos dPos, evalGaussSincCellQ48 9 subPos dPos,
      evalGaussSincCellQ48 8 subPos dPos,  evalGaussSincCellQ48 7 subPos dPos,
      evalGaussSincCellQ48 6 subPos dPos,  evalGaussSincCellQ48 5 subPos dPos,
      evalGaussSincCellQ48 4 subPos dPos,  evalGaussSincCellQ48 3 subPos dPos,
      evalGaussSincCellQ48 2 subPos dPos,  evalGaussSincCellQ48 1 subPos dPos,
      evalGaussSincCellQ48 0 subPos dPos ]
  let negW :=
    if Nat.beq uFrac48 0 then
      let dEdge := Nat.add B48 (1 <<< 41)
      [ evalGaussSincCellQ48 0 63 dEdge,  evalGaussSincCellQ48 1 63 dEdge,
        evalGaussSincCellQ48 2 63 dEdge,  evalGaussSincCellQ48 3 63 dEdge,
        evalGaussSincCellQ48 4 63 dEdge,  evalGaussSincCellQ48 5 63 dEdge,
        evalGaussSincCellQ48 6 63 dEdge,  evalGaussSincCellQ48 7 63 dEdge,
        evalGaussSincCellQ48 8 63 dEdge,  evalGaussSincCellQ48 9 63 dEdge,
        evalGaussSincCellQ48 10 63 dEdge, evalGaussSincCellQ48 11 63 dEdge,
        evalGaussSincCellQ48 12 63 dEdge ]
    else
      let uNeg := Nat.sub Q48 uFrac48
      let subNeg := Nat.shiftRight uNeg 42
      let remNeg := Nat.land uNeg ((1 <<< 42) - 1)
      let dNeg := Nat.sub (Nat.add B48 remNeg) (1 <<< 41)
      [ evalGaussSincCellQ48 0 subNeg dNeg,  evalGaussSincCellQ48 1 subNeg dNeg,
        evalGaussSincCellQ48 2 subNeg dNeg,  evalGaussSincCellQ48 3 subNeg dNeg,
        evalGaussSincCellQ48 4 subNeg dNeg,  evalGaussSincCellQ48 5 subNeg dNeg,
        evalGaussSincCellQ48 6 subNeg dNeg,  evalGaussSincCellQ48 7 subNeg dNeg,
        evalGaussSincCellQ48 8 subNeg dNeg,  evalGaussSincCellQ48 9 subNeg dNeg,
        evalGaussSincCellQ48 10 subNeg dNeg, evalGaussSincCellQ48 11 subNeg dNeg,
        evalGaussSincCellQ48 12 subNeg dNeg ]
  posW ++ negW

end PackedTab

/-! ### 3. Compile-Time `F128` Verification of All `832` Cells (`13 × 64` Blocks) -/

section TabVerify

def checkN48Coeff (c : Nat) (f : F128) : Bool :=
  Nat.ble (Nat.sub B48 (Nat.mul 4 Q48)) c &&
  Nat.ble c (Nat.add B48 (Nat.mul 4 Q48)) &&
  Nat.ble ((((Nat.shiftLeft c 80 : Int) - (Nat.shiftLeft B48 80 : Int)) - f.c).natAbs + f.r) (1 <<< 80)

@[inline] def checkN48Quad (entry : Nat) (c0F c1F c2F c3F : F128) : Bool :=
  checkN48Coeff (Nat.land entry TAB_MASK64) c0F &&
  checkN48Coeff (Nat.land (Nat.shiftRight entry 64) TAB_MASK64) c1F &&
  checkN48Coeff (Nat.land (Nat.shiftRight entry 128) TAB_MASK64) c2F &&
  checkN48Coeff (Nat.land (Nat.shiftRight entry 192) TAB_MASK64) c3F

def cellSincF128 (k i : Nat) (cs : F128 × F128) : F128 × F128 × F128 × F128 :=
  let xNum := 128 * k + 2 * i + 1
  let invV := (invPiF.smul 128).divNat xNum
  let f0 := cs.2.mul invV
  let f1 := ((piF.mul cs.1).sub (piF.mul f0)).mul invV
  let pi2 := piF.mul piF
  let f2 := (((pi2.mul cs.2).neg).sub ((piF.mul f1).smul 2)).mul invV
  let pi3 := pi2.mul piF
  let f3 := (((pi3.mul cs.1).neg).sub ((piF.mul f2).smul 3)).mul invV
  (f0, f1, f2, f3)

def cellExpF128 (k i : Nat) (eVal : F128) : F128 × F128 × F128 :=
  let aF := F128.ofRat false 625 5618
  let xF := F128.ofRat false (128 * k + 2 * i + 1) 128
  let ax := aF.mul xF
  let ax2 := ax.mul ax
  let e1 := (ax.smul (-2)).mul eVal
  let e2 := ((ax2.smul 4).sub (aF.smul 2)).mul eVal
  let e3 := (((ax2.mul ax).smul (-8)).add ((aF.mul ax).smul 12)).mul eVal
  (e1, e2, e3)

def checkTabCell (k i entry : Nat) (cs : F128 × F128) (eVal : F128) : Bool :=
  let fs := cellSincF128 k i cs
  let es := cellExpF128 k i eVal
  let c0F := fs.1.mul eVal
  let c1F := (fs.2.1.mul eVal).add (fs.1.mul es.1)
  let c2F := (((fs.2.2.1.mul eVal).add ((fs.2.1.mul es.1).smul 2)).add (fs.1.mul es.2.1)).divPow2 1
  let c3F := ((((fs.2.2.2.mul eVal).add ((fs.2.2.1.mul es.1).smul 3)).add ((fs.2.1.mul es.2.1).smul 3)).add (fs.1.mul es.2.2)).divNat 6
  checkN48Quad entry c0F c1F c2F c3F

def checkTabMicro (k : Nat) (stepCS : F128 × F128) (qExp : F128) :
    Nat → Nat → Nat → F128 × F128 → F128 → F128 → Bool
  | 0, _, _, _, _, _ => true
  | n + 1, i, blk, cs, eVal, rVal =>
    checkTabCell k i (Nat.land blk MASK256) cs eVal &&
      checkTabMicro k stepCS qExp n (i + 1) (Nat.shiftRight blk 256)
        (C128.rotate cs stepCS) (eVal.mul rVal) (rVal.mul qExp)

def stepExpChirp (qExp : F128) : Nat → F128 → F128 → F128 × F128
  | 0, e, r => (e, r)
  | t + 1, e, r => stepExpChirp qExp t (e.mul r) (r.mul qExp)

/-- Fast single-pass 64-cell verifier using 1 `cosSin128` + 3 `expNeg128` + 0 `F128.invPos`!
    `cs` is refreshed every 16 cells from a pre-squared `step16` (depth 16 → `≤ 8` bits growth);
    `eVal`/`rVal` has additive error growth (`≤ 12` bits across 64 cells) since `0 < e, r ≤ 1`. -/
def checkTabBlkQuads (k : Nat) (step1 step16 : F128 × F128) (qExp : F128) :
    Nat → Nat → Nat → F128 × F128 → F128 → F128 → Bool
  | 0, _, _, _, _, _ => true
  | m + 1, qIdx, blk, csQ, eVal, rVal =>
    checkTabMicro k step1 qExp 16 (16 * qIdx) blk csQ eVal rVal &&
      let erNext := stepExpChirp qExp 16 eVal rVal
      checkTabBlkQuads k step1 step16 qExp m (qIdx + 1) (Nat.shiftRight blk (16 * 256))
        (C128.rotate csQ step16) erNext.1 erNext.2

@[inline] def opt4Bind {α β γ δ : Type} (oa : Option α) (ob : Option β) (oc : Option γ) (od : Option δ)
    (f : α → β → γ → δ → Bool) : Bool :=
  match oa, ob, oc, od with
  | some a, some b, some c, some d => f a b c d
  | _, _, _, _ => false

def checkTabBlk (k blk : Nat) : Bool :=
  opt4Bind (cosSin128 (piF.divPow2 7))
    (expNeg128 (F128.ofRat false (625 * (128 * k + 1) * (128 * k + 1)) (5618 * 16384)))
    (expNeg128 (F128.ofRat false (625 * (4 * (128 * k + 1) + 4)) (5618 * 16384)))
    (expNeg128 (F128.ofRat false 1250 (5618 * 4096))) fun csHalf e0 r0 qExp =>
    let step1 := C128.rotate csHalf csHalf
    let step2 := C128.rotate step1 step1
    let step4 := C128.rotate step2 step2
    let step8 := C128.rotate step4 step4
    let step16 := C128.rotate step8 step8
    let cs0 := if k % 2 == 1 then (csHalf.1.neg, csHalf.2.neg) else csHalf
    checkTabBlkQuads k step1 step16 qExp 4 0 blk cs0 e0 r0

private theorem tabBlk0_ok : checkTabBlk 0 tabBlk0 = true := by decide +kernel
private theorem tabBlk1_ok : checkTabBlk 1 tabBlk1 = true := by decide +kernel
private theorem tabBlk2_ok : checkTabBlk 2 tabBlk2 = true := by decide +kernel
private theorem tabBlk3_ok : checkTabBlk 3 tabBlk3 = true := by decide +kernel
private theorem tabBlk4_ok : checkTabBlk 4 tabBlk4 = true := by decide +kernel
private theorem tabBlk5_ok : checkTabBlk 5 tabBlk5 = true := by decide +kernel
private theorem tabBlk6_ok : checkTabBlk 6 tabBlk6 = true := by decide +kernel
private theorem tabBlk7_ok : checkTabBlk 7 tabBlk7 = true := by decide +kernel
private theorem tabBlk8_ok : checkTabBlk 8 tabBlk8 = true := by decide +kernel
private theorem tabBlk9_ok : checkTabBlk 9 tabBlk9 = true := by decide +kernel
private theorem tabBlk10_ok : checkTabBlk 10 tabBlk10 = true := by decide +kernel
private theorem tabBlk11_ok : checkTabBlk 11 tabBlk11 = true := by decide +kernel
private theorem tabBlk12_ok : checkTabBlk 12 tabBlk12 = true := by decide +kernel

private theorem checkN48Coeff_sound {c : Nat} {f : F128} {x : ℝ} (hf : f.Encloses x)
    (hok : checkN48Coeff c f = true) :
    |n48Val c| ≤ 4 ∧ |n48Val c - x| ≤ 1 / Q48R := by
  unfold checkN48Coeff at hok
  simp only [Bool.and_eq_true] at hok
  have hlo : B48 - 4 * Q48 ≤ c := by
    simpa only [nat_sub_eq, nat_mul_eq] using Nat.le_of_ble_eq_true hok.1.1
  have hhi : c ≤ B48 + 4 * Q48 := by
    simpa only [nat_add_eq, nat_mul_eq] using Nat.le_of_ble_eq_true hok.1.2
  have hle : ((((Nat.shiftLeft c 80 : Int) - (Nat.shiftLeft B48 80 : Int)) - f.c).natAbs) + f.r ≤ 2 ^ 80 := by
    have h1 := Nat.le_of_ble_eq_true hok.2
    have h2 : (1 <<< 80 : Nat) = 2 ^ 80 := by rw [Nat.shiftLeft_eq, one_mul]
    rwa [h2] at h1
  have hBge : 4 * Q48 ≤ B48 := by unfold B48 Q48; decide
  have hAbs : |n48Val c| ≤ 4 := by
    unfold n48Val B48R
    rw [abs_div, abs_of_pos Q48R_pos, div_le_iff₀ Q48R_pos]
    have h1 : ((B48 - 4 * Q48 : Nat) : ℝ) ≤ (c : ℝ) := Nat.cast_le.mpr hlo
    have h2 : (c : ℝ) ≤ ((B48 + 4 * Q48 : Nat) : ℝ) := Nat.cast_le.mpr hhi
    rw [Nat.cast_sub hBge, Nat.cast_mul] at h1
    rw [Nat.cast_add, Nat.cast_mul] at h2
    have hQ : (Q48 : ℝ) = Q48R := rfl
    have h4 : ((4 : Nat) : ℝ) = 4 := by norm_num
    rw [hQ, h4] at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
  have hQeq : ((Q : Nat) : ℝ) = Q48R * ((2 ^ 80 : Nat) : ℝ) := by unfold Q BITS Q48R Q48; norm_num
  have h1 : |n48Val c - (f.c : ℝ) / (Q : Nat)| =
      ((((((Nat.shiftLeft c 80 : Int) - (Nat.shiftLeft B48 80 : Int)) - f.c).natAbs : Nat) : ℝ)) / (Q : Nat) := by
    have hrew : n48Val c = ((((Nat.shiftLeft c 80 : Int) - (Nat.shiftLeft B48 80 : Int) : Int) : ℝ)) / (Q : Nat) := by
      unfold n48Val B48R
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, nat_shiftLeft_mul, nat_shiftLeft_mul,
        Nat.cast_mul, Nat.cast_mul, ← sub_mul, hQeq,
        mul_div_mul_right _ _ (by positivity : ((2 ^ 80 : Nat) : ℝ) ≠ 0)]
    rw [hrew, ← sub_div, abs_div, abs_of_pos hQR, ← Int.cast_sub, ← Int.cast_abs, ← Nat.cast_natAbs]
  have htri := abs_sub_le (n48Val c) ((f.c : ℝ) / (Q : Nat)) x
  have hfx : |(f.c : ℝ) / (Q : Nat) - x| ≤ (f.r : ℝ) / (Q : Nat) := by rw [abs_sub_comm]; exact hf
  have hsum : ((((((Nat.shiftLeft c 80 : Int) - (Nat.shiftLeft B48 80 : Int)) - f.c).natAbs : Nat) : ℝ)) / (Q : Nat) +
      (f.r : ℝ) / (Q : Nat) ≤ 1 / Q48R := by
    rw [← add_div, ← Nat.cast_add, hQeq, div_le_iff₀ (mul_pos Q48R_pos (by positivity)),
      ← mul_assoc, one_div_mul_cancel Q48R_pos.ne', one_mul]
    exact_mod_cast hle
  exact ⟨hAbs, by linarith⟩

private theorem checkN48Quad_sound {entry : Nat} {c0F c1F c2F c3F : F128} {x0 x1 x2 x3 : ℝ}
    (h0 : c0F.Encloses x0) (h1 : c1F.Encloses x1) (h2 : c2F.Encloses x2) (h3 : c3F.Encloses x3)
    (hok : checkN48Quad entry c0F c1F c2F c3F = true) :
    (|n48Val (Nat.land entry TAB_MASK64)| ≤ 4 ∧ |n48Val (Nat.land entry TAB_MASK64) - x0| ≤ 1 / Q48R) ∧
    (|n48Val (Nat.land (Nat.shiftRight entry 64) TAB_MASK64)| ≤ 4 ∧
     |n48Val (Nat.land (Nat.shiftRight entry 64) TAB_MASK64) - x1| ≤ 1 / Q48R) ∧
    (|n48Val (Nat.land (Nat.shiftRight entry 128) TAB_MASK64)| ≤ 4 ∧
     |n48Val (Nat.land (Nat.shiftRight entry 128) TAB_MASK64) - x2| ≤ 1 / Q48R) ∧
    (|n48Val (Nat.land (Nat.shiftRight entry 192) TAB_MASK64)| ≤ 4 ∧
     |n48Val (Nat.land (Nat.shiftRight entry 192) TAB_MASK64) - x3| ≤ 1 / Q48R) := by
  unfold checkN48Quad at hok
  simp only [Bool.and_eq_true] at hok
  exact ⟨checkN48Coeff_sound h0 hok.1.1.1,
         checkN48Coeff_sound h1 hok.1.1.2,
         checkN48Coeff_sound h2 hok.1.2,
         checkN48Coeff_sound h3 hok.2⟩

private theorem cellSincF128_spec {k i : Nat} {cs : F128 × F128}
    (hcs : cs.1.Encloses (Real.cos (Real.pi * ((128 * k + 2 * i + 1 : Nat) : ℝ) / 128)) ∧
           cs.2.Encloses (Real.sin (Real.pi * ((128 * k + 2 * i + 1 : Nat) : ℝ) / 128))) :
    let x0 : ℝ := ((128 * k + 2 * i + 1 : Nat) : ℝ) / 128
    let fs := cellSincF128 k i cs
    fs.1.Encloses (sincDerivR 0 x0) ∧ fs.2.1.Encloses (sincDerivR 1 x0) ∧
    fs.2.2.1.Encloses (sincDerivR 2 x0) ∧ fs.2.2.2.Encloses (sincDerivR 3 x0) := by
  intro x0
  have hxPos : 0 < x0 := by dsimp only [x0]; positivity
  have harg : Real.pi * ((128 * k + 2 * i + 1 : Nat) : ℝ) / 128 = Real.pi * x0 := by dsimp only [x0]; ring
  rw [harg] at hcs
  have hcl := sincDerivR_closed_pos hxPos; dsimp only at hcl
  unfold cellSincF128; dsimp only
  set xNum := 128 * k + 2 * i + 1
  set invV := (invPiF.smul 128).divNat xNum
  have hinvE : invV.Encloses (Real.pi * x0)⁻¹ := by
    have h1 := F128.divNat_encloses (show 0 < xNum by dsimp only [xNum]; omega)
      (F128.smul_encloses 128 invPiF_encloses)
    have hrew : ((128 : Int) : ℝ) * Real.pi⁻¹ / (xNum : ℝ) = (Real.pi * x0)⁻¹ := by
      dsimp only [x0, xNum]; rw [Int.cast_ofNat]
      have hxN : ((128 * k + 2 * i + 1 : Nat) : ℝ) ≠ 0 := by positivity
      field_simp [Real.pi_ne_zero, hxN]
    rwa [hrew] at h1
  set f0 := cs.2.mul invV
  have hf0E : f0.Encloses (sincDerivR 0 x0) := by
    rw [hcl.1, div_eq_mul_inv]; exact F128.mul_encloses hcs.2 hinvE
  set f1 := ((piF.mul cs.1).sub (piF.mul f0)).mul invV
  have hf1E : f1.Encloses (sincDerivR 1 x0) := by
    rw [hcl.2.1, ← hcl.1, div_eq_mul_inv]
    exact F128.mul_encloses (F128.sub_encloses (F128.mul_encloses piF_encloses hcs.1)
      (F128.mul_encloses piF_encloses hf0E)) hinvE
  set pi2 := piF.mul piF
  have hpi2E : pi2.Encloses (Real.pi ^ 2) := by
    simpa [pi2, sq] using F128.mul_encloses piF_encloses piF_encloses
  set f2 := (((pi2.mul cs.2).neg).sub ((piF.mul f1).smul 2)).mul invV
  have hf2E : f2.Encloses (sincDerivR 2 x0) := by
    rw [hcl.2.2.1, ← hcl.2.1, div_eq_mul_inv]
    refine F128.mul_encloses (F128.sub_encloses ?_ ?_) hinvE
    · have h := F128.neg_encloses (F128.mul_encloses hpi2E hcs.2)
      rwa [show -(Real.pi ^ 2 * Real.sin (Real.pi * x0)) = -Real.pi ^ 2 * Real.sin (Real.pi * x0) by ring] at h
    · have h := F128.smul_encloses 2 (F128.mul_encloses piF_encloses hf1E)
      rwa [show ((2 : Int) : ℝ) * (Real.pi * sincDerivR 1 x0) = 2 * Real.pi * sincDerivR 1 x0 by rw [Int.cast_ofNat]; ring] at h
  set pi3 := pi2.mul piF
  have hpi3E : pi3.Encloses (Real.pi ^ 3) := by
    simpa [pi3, pow_succ] using F128.mul_encloses hpi2E piF_encloses
  have hf3E : (((pi3.mul cs.1).neg).sub ((piF.mul f2).smul 3) |>.mul invV).Encloses (sincDerivR 3 x0) := by
    rw [hcl.2.2.2, ← hcl.2.2.1, div_eq_mul_inv]
    refine F128.mul_encloses (F128.sub_encloses ?_ ?_) hinvE
    · have h := F128.neg_encloses (F128.mul_encloses hpi3E hcs.1)
      rwa [show -(Real.pi ^ 3 * Real.cos (Real.pi * x0)) = -Real.pi ^ 3 * Real.cos (Real.pi * x0) by ring] at h
    · have h := F128.smul_encloses 3 (F128.mul_encloses piF_encloses hf2E)
      rwa [show ((3 : Int) : ℝ) * (Real.pi * sincDerivR 2 x0) = 3 * Real.pi * sincDerivR 2 x0 by rw [Int.cast_ofNat]; ring] at h
  exact ⟨hf0E, hf1E, hf2E, hf3E⟩

private theorem cellExpF128_spec {k i : Nat} {eVal : F128}
    (he : eVal.Encloses (gExp0 (((128 * k + 2 * i + 1 : Nat) : ℝ) / 128))) :
    let x0 : ℝ := ((128 * k + 2 * i + 1 : Nat) : ℝ) / 128
    let es := cellExpF128 k i eVal
    es.1.Encloses (gExp1 x0) ∧ es.2.1.Encloses (gExp2 x0) ∧ es.2.2.Encloses (gExp3 x0) := by
  intro x0
  have he0 : eVal.Encloses (gExp0 x0) := he
  unfold cellExpF128; dsimp only
  set aF := F128.ofRat false 625 5618
  set xF := F128.ofRat false (128 * k + 2 * i + 1) 128
  have haE : aF.Encloses gAlpha := by
    simpa [aF, gAlpha, sfrac_false_div] using F128.ofRat_encloses (by decide : 0 < 5618) false (a := 625)
  have hxE : xF.Encloses x0 := by
    simpa [xF, x0, sfrac_false_div] using F128.ofRat_encloses (by decide : 0 < 128) false (a := 128 * k + 2 * i + 1)
  have haxE : (aF.mul xF).Encloses (gAlpha * x0) := F128.mul_encloses haE hxE
  have hax2E : ((aF.mul xF).mul (aF.mul xF)).Encloses (gAlpha ^ 2 * x0 ^ 2) := by
    have h := F128.mul_encloses haxE haxE
    rwa [show gAlpha * x0 * (gAlpha * x0) = gAlpha ^ 2 * x0 ^ 2 by ring] at h
  refine ⟨?_, ?_, ?_⟩
  · have h := F128.mul_encloses (F128.smul_encloses (-2) haxE) he0
    rwa [show ((-2 : Int) : ℝ) * (gAlpha * x0) * gExp0 x0 = gExp1 x0 by unfold gExp1; push_cast; ring] at h
  · have h := F128.mul_encloses (F128.sub_encloses (F128.smul_encloses 4 hax2E) (F128.smul_encloses 2 haE)) he0
    rwa [show (((4 : Int) : ℝ) * (gAlpha ^ 2 * x0 ^ 2) - ((2 : Int) : ℝ) * gAlpha) * gExp0 x0 = gExp2 x0 by unfold gExp2; push_cast; ring] at h
  · have hax3 := F128.mul_encloses hax2E haxE
    have h := F128.mul_encloses (F128.add_encloses (F128.smul_encloses (-8) hax3)
      (F128.smul_encloses 12 (F128.mul_encloses haE haxE))) he0
    rwa [show (((-8 : Int) : ℝ) * (gAlpha ^ 2 * x0 ^ 2 * (gAlpha * x0)) +
      ((12 : Int) : ℝ) * (gAlpha * (gAlpha * x0))) * gExp0 x0 = gExp3 x0 by unfold gExp3; push_cast; ring] at h

private theorem checkTabCell_sound {k i entry : Nat} {cs : F128 × F128} {eVal : F128}
    (hcs : cs.1.Encloses (Real.cos (Real.pi * ((128 * k + 2 * i + 1 : Nat) : ℝ) / 128)) ∧
           cs.2.Encloses (Real.sin (Real.pi * ((128 * k + 2 * i + 1 : Nat) : ℝ) / 128)))
    (he : eVal.Encloses (gExp0 (((128 * k + 2 * i + 1 : Nat) : ℝ) / 128)))
    (hok : checkTabCell k i entry cs eVal = true) :
    let x0 : ℝ := ((128 * k + 2 * i + 1 : Nat) : ℝ) / 128
    let c0 := Nat.land entry TAB_MASK64
    let c1 := Nat.land (Nat.shiftRight entry 64) TAB_MASK64
    let c2 := Nat.land (Nat.shiftRight entry 128) TAB_MASK64
    let c3 := Nat.land (Nat.shiftRight entry 192) TAB_MASK64
    (|n48Val c0| ≤ 4 ∧ |n48Val c0 - gSinc0 x0| ≤ 1 / Q48R) ∧
    (|n48Val c1| ≤ 4 ∧ |n48Val c1 - gSinc1 x0| ≤ 1 / Q48R) ∧
    (|n48Val c2| ≤ 4 ∧ |n48Val c2 - gSinc2 x0 / 2| ≤ 1 / Q48R) ∧
    (|n48Val c3| ≤ 4 ∧ |n48Val c3 - gSinc3 x0 / 6| ≤ 1 / Q48R) := by
  intro x0 c0 c1 c2 c3
  have he0 : eVal.Encloses (gExp0 x0) := he
  obtain ⟨hf0E, hf1E, hf2E, hf3E⟩ := cellSincF128_spec hcs
  obtain ⟨he1E, he2E, he3E⟩ := cellExpF128_spec he
  set fs := cellSincF128 k i cs
  set es := cellExpF128 k i eVal
  have hc0E : (fs.1.mul eVal).Encloses (gSinc0 x0) := F128.mul_encloses hf0E he0
  have hc1E : ((fs.2.1.mul eVal).add (fs.1.mul es.1)).Encloses (gSinc1 x0) :=
    F128.add_encloses (F128.mul_encloses hf1E he0) (F128.mul_encloses hf0E he1E)
  have hc2E : ((((fs.2.2.1.mul eVal).add ((fs.2.1.mul es.1).smul 2)).add (fs.1.mul es.2.1)).divPow2 1).Encloses (gSinc2 x0 / 2) := by
    have h := F128.divPow2_encloses 1 (F128.add_encloses
      (F128.add_encloses (F128.mul_encloses hf2E he0) (F128.smul_encloses 2 (F128.mul_encloses hf1E he1E)))
      (F128.mul_encloses hf0E he2E))
    rwa [show (sincDerivR 2 x0 * gExp0 x0 + ((2 : Int) : ℝ) * (sincDerivR 1 x0 * gExp1 x0) +
      sincDerivR 0 x0 * gExp2 x0) / ((2 ^ 1 : Nat) : ℝ) = gSinc2 x0 / 2 by unfold gSinc2; push_cast; ring] at h
  have hc3E : (((((fs.2.2.2.mul eVal).add ((fs.2.2.1.mul es.1).smul 3)).add ((fs.2.1.mul es.2.1).smul 3)).add (fs.1.mul es.2.2)).divNat 6).Encloses (gSinc3 x0 / 6) := by
    have h := F128.divNat_encloses (by decide : 0 < 6) (F128.add_encloses
      (F128.add_encloses
        (F128.add_encloses (F128.mul_encloses hf3E he0) (F128.smul_encloses 3 (F128.mul_encloses hf2E he1E)))
        (F128.smul_encloses 3 (F128.mul_encloses hf1E he2E)))
      (F128.mul_encloses hf0E he3E))
    rwa [show (sincDerivR 3 x0 * gExp0 x0 + ((3 : Int) : ℝ) * (sincDerivR 2 x0 * gExp1 x0) +
      ((3 : Int) : ℝ) * (sincDerivR 1 x0 * gExp2 x0) + sincDerivR 0 x0 * gExp3 x0) / ((6 : Nat) : ℝ) =
      gSinc3 x0 / 6 by unfold gSinc3; push_cast; ring] at h
  unfold checkTabCell at hok
  exact checkN48Quad_sound hc0E hc1E hc2E hc3E hok

private lemma nat_shiftRight_shiftRight (x a b : Nat) :
    Nat.shiftRight (Nat.shiftRight x a) b = Nat.shiftRight x (a + b) := by
  rw [nat_shiftRight_div, nat_shiftRight_div, nat_shiftRight_div, Nat.div_div_eq_div_mul, ← Nat.pow_add]

private theorem checkTabMicro_sound {k : Nat} {stepCS : F128 × F128} {qExp : F128}
    (hstep : stepCS.1.Encloses (Real.cos (Real.pi / 64)) ∧ stepCS.2.Encloses (Real.sin (Real.pi / 64)))
    (hq : qExp.Encloses (Real.exp (-2 * gAlpha / 4096))) :
    ∀ (n i blk : Nat) (cs : F128 × F128) (eVal rVal : F128),
      (cs.1.Encloses (Real.cos (Real.pi * ((128 * k + 2 * i + 1 : Nat) : ℝ) / 128)) ∧
       cs.2.Encloses (Real.sin (Real.pi * ((128 * k + 2 * i + 1 : Nat) : ℝ) / 128))) →
      eVal.Encloses (gExp0 (((128 * k + 2 * i + 1 : Nat) : ℝ) / 128)) →
      rVal.Encloses (Real.exp (-gAlpha * (2 * (((128 * k + 2 * i + 1 : Nat) : ℝ) / 128) / 64 + 1 / 4096))) →
      checkTabMicro k stepCS qExp n i blk cs eVal rVal = true →
      ∀ j < n,
        let entry := Nat.land (Nat.shiftRight blk (j * 256)) MASK256
        let x0 : ℝ := ((128 * k + 2 * (i + j) + 1 : Nat) : ℝ) / 128
        let c0 := Nat.land entry TAB_MASK64
        let c1 := Nat.land (Nat.shiftRight entry 64) TAB_MASK64
        let c2 := Nat.land (Nat.shiftRight entry 128) TAB_MASK64
        let c3 := Nat.land (Nat.shiftRight entry 192) TAB_MASK64
        (|n48Val c0| ≤ 4 ∧ |n48Val c0 - gSinc0 x0| ≤ 1 / Q48R) ∧
        (|n48Val c1| ≤ 4 ∧ |n48Val c1 - gSinc1 x0| ≤ 1 / Q48R) ∧
        (|n48Val c2| ≤ 4 ∧ |n48Val c2 - gSinc2 x0 / 2| ≤ 1 / Q48R) ∧
        (|n48Val c3| ≤ 4 ∧ |n48Val c3 - gSinc3 x0 / 6| ≤ 1 / Q48R)
  | 0, _, _, _, _, _, _, _, _, _, _, hj => by omega
  | n + 1, i, blk, cs, eVal, rVal, hcs, he, hr, hok, j, hj => by
    unfold checkTabMicro at hok
    simp only [Bool.and_eq_true] at hok
    cases j with
    | zero =>
      have h0 := checkTabCell_sound hcs he hok.1
      have hsh0 : Nat.shiftRight blk (0 * 256) = blk := by simp
      have ha0 : i + 0 = i := Nat.add_zero i
      simpa only [hsh0, ha0] using h0
    | succ j' =>
      have hcs' : (C128.rotate cs stepCS).1.Encloses
            (Real.cos (Real.pi * ((128 * k + 2 * (i + 1) + 1 : Nat) : ℝ) / 128)) ∧
          (C128.rotate cs stepCS).2.Encloses
            (Real.sin (Real.pi * ((128 * k + 2 * (i + 1) + 1 : Nat) : ℝ) / 128)) := by
        have hrot := C128.rotate_encloses hcs hstep
        have harg : Real.pi * ((128 * k + 2 * i + 1 : Nat) : ℝ) / 128 + Real.pi / 64 =
            Real.pi * ((128 * k + 2 * (i + 1) + 1 : Nat) : ℝ) / 128 := by push_cast; ring
        rwa [harg] at hrot
      have he' : (eVal.mul rVal).Encloses (gExp0 (((128 * k + 2 * (i + 1) + 1 : Nat) : ℝ) / 128)) := by
        have hm := F128.mul_encloses he hr
        convert hm using 1
        unfold gExp0; rw [← Real.exp_add]; congr 1; push_cast; ring
      have hr' : (rVal.mul qExp).Encloses
          (Real.exp (-gAlpha * (2 * (((128 * k + 2 * (i + 1) + 1 : Nat) : ℝ) / 128) / 64 + 1 / 4096))) := by
        have hm := F128.mul_encloses hr hq
        convert hm using 1
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have ih := checkTabMicro_sound hstep hq n (i + 1) (Nat.shiftRight blk 256)
        (C128.rotate cs stepCS) (eVal.mul rVal) (rVal.mul qExp) hcs' he' hr' hok.2 j' (by omega)
      have hsh : Nat.shiftRight (Nat.shiftRight blk 256) (j' * 256) =
          Nat.shiftRight blk ((j' + 1) * 256) := by
        rw [nat_shiftRight_shiftRight]; congr 1; omega
      have hidx : i + 1 + j' = i + (j' + 1) := by omega
      simpa only [hsh, hidx] using ih

private theorem stepExpChirp_sound {k : Nat} {qExp : F128}
    (hq : qExp.Encloses (Real.exp (-2 * gAlpha / 4096))) :
    ∀ (t i : Nat) (eVal rVal : F128),
      eVal.Encloses (gExp0 (((128 * k + 2 * i + 1 : Nat) : ℝ) / 128)) →
      rVal.Encloses (Real.exp (-gAlpha * (2 * (((128 * k + 2 * i + 1 : Nat) : ℝ) / 128) / 64 + 1 / 4096))) →
      (stepExpChirp qExp t eVal rVal).1.Encloses (gExp0 (((128 * k + 2 * (i + t) + 1 : Nat) : ℝ) / 128)) ∧
      (stepExpChirp qExp t eVal rVal).2.Encloses
        (Real.exp (-gAlpha * (2 * (((128 * k + 2 * (i + t) + 1 : Nat) : ℝ) / 128) / 64 + 1 / 4096)))
  | 0, _, eVal, rVal, he, hr => by
    change eVal.Encloses _ ∧ rVal.Encloses _
    simpa only [Nat.add_zero] using ⟨he, hr⟩
  | t + 1, i, eVal, rVal, he, hr => by
    have he' : (eVal.mul rVal).Encloses (gExp0 (((128 * k + 2 * (i + 1) + 1 : Nat) : ℝ) / 128)) := by
      have hm := F128.mul_encloses he hr
      convert hm using 1; unfold gExp0; rw [← Real.exp_add]; congr 1; push_cast; ring
    have hr' : (rVal.mul qExp).Encloses
        (Real.exp (-gAlpha * (2 * (((128 * k + 2 * (i + 1) + 1 : Nat) : ℝ) / 128) / 64 + 1 / 4096))) := by
      have hm := F128.mul_encloses hr hq
      convert hm using 1; rw [← Real.exp_add]; congr 1; push_cast; ring
    have ih := stepExpChirp_sound hq t (i + 1) (eVal.mul rVal) (rVal.mul qExp) he' hr'
    have hidx : i + 1 + t = i + (t + 1) := by omega
    simpa only [stepExpChirp, hidx] using ih

private theorem checkTabBlkQuads_sound {k : Nat} {step1 step16 : F128 × F128} {qExp : F128}
    (hstep1 : step1.1.Encloses (Real.cos (Real.pi / 64)) ∧ step1.2.Encloses (Real.sin (Real.pi / 64)))
    (hstep16 : step16.1.Encloses (Real.cos (Real.pi / 4)) ∧ step16.2.Encloses (Real.sin (Real.pi / 4)))
    (hq : qExp.Encloses (Real.exp (-2 * gAlpha / 4096))) :
    ∀ (m qIdx blk : Nat) (csQ : F128 × F128) (eVal rVal : F128),
      (csQ.1.Encloses (Real.cos (Real.pi * ((128 * k + 2 * (16 * qIdx) + 1 : Nat) : ℝ) / 128)) ∧
       csQ.2.Encloses (Real.sin (Real.pi * ((128 * k + 2 * (16 * qIdx) + 1 : Nat) : ℝ) / 128))) →
      eVal.Encloses (gExp0 (((128 * k + 2 * (16 * qIdx) + 1 : Nat) : ℝ) / 128)) →
      rVal.Encloses (Real.exp (-gAlpha * (2 * (((128 * k + 2 * (16 * qIdx) + 1 : Nat) : ℝ) / 128) / 64 + 1 / 4096))) →
      checkTabBlkQuads k step1 step16 qExp m qIdx blk csQ eVal rVal = true →
      ∀ j < 16 * m,
        let entry := Nat.land (Nat.shiftRight blk (j * 256)) MASK256
        let x0 : ℝ := ((128 * k + 2 * (16 * qIdx + j) + 1 : Nat) : ℝ) / 128
        let c0 := Nat.land entry TAB_MASK64
        let c1 := Nat.land (Nat.shiftRight entry 64) TAB_MASK64
        let c2 := Nat.land (Nat.shiftRight entry 128) TAB_MASK64
        let c3 := Nat.land (Nat.shiftRight entry 192) TAB_MASK64
        (|n48Val c0| ≤ 4 ∧ |n48Val c0 - gSinc0 x0| ≤ 1 / Q48R) ∧
        (|n48Val c1| ≤ 4 ∧ |n48Val c1 - gSinc1 x0| ≤ 1 / Q48R) ∧
        (|n48Val c2| ≤ 4 ∧ |n48Val c2 - gSinc2 x0 / 2| ≤ 1 / Q48R) ∧
        (|n48Val c3| ≤ 4 ∧ |n48Val c3 - gSinc3 x0 / 6| ≤ 1 / Q48R)
  | 0, _, _, _, _, _, _, _, _, _, _, hj => by omega
  | m + 1, qIdx, blk, csQ, eVal, rVal, hcs, he, hr, hok, j, hj => by
    unfold checkTabBlkQuads at hok; dsimp only at hok
    simp only [Bool.and_eq_true] at hok
    by_cases hj16 : j < 16
    · exact checkTabMicro_sound hstep1 hq 16 (16 * qIdx) blk csQ eVal rVal hcs he hr hok.1 j hj16
    · have hcs' : (C128.rotate csQ step16).1.Encloses
            (Real.cos (Real.pi * ((128 * k + 2 * (16 * (qIdx + 1)) + 1 : Nat) : ℝ) / 128)) ∧
          (C128.rotate csQ step16).2.Encloses
            (Real.sin (Real.pi * ((128 * k + 2 * (16 * (qIdx + 1)) + 1 : Nat) : ℝ) / 128)) := by
        have hrot := C128.rotate_encloses hcs hstep16
        have harg : Real.pi * ((128 * k + 2 * (16 * qIdx) + 1 : Nat) : ℝ) / 128 + Real.pi / 4 =
            Real.pi * ((128 * k + 2 * (16 * (qIdx + 1)) + 1 : Nat) : ℝ) / 128 := by push_cast; ring
        rwa [harg] at hrot
      have her' := stepExpChirp_sound hq 16 (16 * qIdx) eVal rVal he hr
      have hidx16 : 16 * qIdx + 16 = 16 * (qIdx + 1) := by omega
      rw [hidx16] at her'
      have ih := checkTabBlkQuads_sound hstep1 hstep16 hq m (qIdx + 1)
        (Nat.shiftRight blk (16 * 256)) (C128.rotate csQ step16)
        (stepExpChirp qExp 16 eVal rVal).1 (stepExpChirp qExp 16 eVal rVal).2
        hcs' her'.1 her'.2 hok.2 (j - 16) (by omega)
      have hsh : Nat.shiftRight (Nat.shiftRight blk (16 * 256)) ((j - 16) * 256) =
          Nat.shiftRight blk (j * 256) := by
        rw [nat_shiftRight_shiftRight]
        exact congrArg (Nat.shiftRight blk) (by omega)
      have hidx : 16 * (qIdx + 1) + (j - 16) = 16 * qIdx + j := by omega
      simpa only [hsh, hidx] using ih

private theorem opt4Bind_true {α β γ δ : Type}
    {oa : Option α} {ob : Option β} {oc : Option γ} {od : Option δ}
    {f : α → β → γ → δ → Bool}
    (h : opt4Bind oa ob oc od f = true) :
    ∃ a b c d, oa = some a ∧ ob = some b ∧ oc = some c ∧ od = some d ∧ f a b c d = true := by
  unfold opt4Bind at h
  cases oa <;> cases ob <;> cases oc <;> cases od <;> simp_all

private theorem checkTabBlk_sound {k blk : Nat} (hok : checkTabBlk k blk = true) (i : Nat) (hi : i < 64) :
    let entry := Nat.land (Nat.shiftRight blk (i * 256)) MASK256
    let x0 : ℝ := ((128 * k + 2 * i + 1 : Nat) : ℝ) / 128
    let c0 := Nat.land entry TAB_MASK64
    let c1 := Nat.land (Nat.shiftRight entry 64) TAB_MASK64
    let c2 := Nat.land (Nat.shiftRight entry 128) TAB_MASK64
    let c3 := Nat.land (Nat.shiftRight entry 192) TAB_MASK64
    (|n48Val c0| ≤ 4 ∧ |n48Val c0 - gSinc0 x0| ≤ 1 / Q48R) ∧
    (|n48Val c1| ≤ 4 ∧ |n48Val c1 - gSinc1 x0| ≤ 1 / Q48R) ∧
    (|n48Val c2| ≤ 4 ∧ |n48Val c2 - gSinc2 x0 / 2| ≤ 1 / Q48R) ∧
    (|n48Val c3| ≤ 4 ∧ |n48Val c3 - gSinc3 x0 / 6| ≤ 1 / Q48R) := by
  unfold checkTabBlk at hok
  obtain ⟨csHalf, e0, r0, qExp, hcs, he0, hr0, hq, hok⟩ := opt4Bind_true hok
  have hhalf : csHalf.1.Encloses (Real.cos (Real.pi / 128)) ∧ csHalf.2.Encloses (Real.sin (Real.pi / 128)) :=
    cosSin128_encloses (by
      have h := F128.divPow2_encloses 7 piF_encloses; convert h using 1) hcs
  set step1 := C128.rotate csHalf csHalf
  have hstep1 : step1.1.Encloses (Real.cos (Real.pi / 64)) ∧ step1.2.Encloses (Real.sin (Real.pi / 64)) := by
    have h := C128.rotate_encloses hhalf hhalf
    rwa [show Real.pi / 128 + Real.pi / 128 = Real.pi / 64 by ring] at h
  set step2 := C128.rotate step1 step1
  have hstep2 : step2.1.Encloses (Real.cos (Real.pi / 32)) ∧ step2.2.Encloses (Real.sin (Real.pi / 32)) := by
    have h := C128.rotate_encloses hstep1 hstep1
    rwa [show Real.pi / 64 + Real.pi / 64 = Real.pi / 32 by ring] at h
  set step4 := C128.rotate step2 step2
  have hstep4 : step4.1.Encloses (Real.cos (Real.pi / 16)) ∧ step4.2.Encloses (Real.sin (Real.pi / 16)) := by
    have h := C128.rotate_encloses hstep2 hstep2
    rwa [show Real.pi / 32 + Real.pi / 32 = Real.pi / 16 by ring] at h
  set step8 := C128.rotate step4 step4
  have hstep8 : step8.1.Encloses (Real.cos (Real.pi / 8)) ∧ step8.2.Encloses (Real.sin (Real.pi / 8)) := by
    have h := C128.rotate_encloses hstep4 hstep4
    rwa [show Real.pi / 16 + Real.pi / 16 = Real.pi / 8 by ring] at h
  set step16 := C128.rotate step8 step8
  have hstep16 : step16.1.Encloses (Real.cos (Real.pi / 4)) ∧ step16.2.Encloses (Real.sin (Real.pi / 4)) := by
    have h := C128.rotate_encloses hstep8 hstep8
    rwa [show Real.pi / 8 + Real.pi / 8 = Real.pi / 4 by ring] at h
  set cs0 := if k % 2 == 1 then (csHalf.1.neg, csHalf.2.neg) else csHalf
  have hcs0E : cs0.1.Encloses
        (Real.cos (Real.pi * ((128 * k + 2 * (16 * 0) + 1 : Nat) : ℝ) / 128)) ∧
      cs0.2.Encloses
        (Real.sin (Real.pi * ((128 * k + 2 * (16 * 0) + 1 : Nat) : ℝ) / 128)) := by
    dsimp only [cs0]
    have harg : Real.pi * ((128 * k + 2 * (16 * 0) + 1 : Nat) : ℝ) / 128 =
        Real.pi / 128 + (k : ℝ) * Real.pi := by push_cast; ring
    rw [harg, Real.cos_add_nat_mul_pi, Real.sin_add_nat_mul_pi]
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · have hb : (k % 2 == 1) = false := by rw [hk0]; decide
      have hpow : (-1 : ℝ) ^ k = 1 := by
        obtain ⟨q, rfl⟩ : ∃ q, k = 2 * q := ⟨k / 2, by omega⟩; rw [pow_mul]; norm_num
      simpa [hb, hpow] using hhalf
    · have hb : (k % 2 == 1) = true := by rw [hk1]; decide
      have hpow : (-1 : ℝ) ^ k = -1 := by
        obtain ⟨q, rfl⟩ : ∃ q, k = 2 * q + 1 := ⟨k / 2, by omega⟩; rw [pow_succ, pow_mul]; norm_num
      simpa [hb, hpow] using ⟨F128.neg_encloses hhalf.1, F128.neg_encloses hhalf.2⟩
  have he0E : e0.Encloses (gExp0 (((128 * k + 2 * (16 * 0) + 1 : Nat) : ℝ) / 128)) := by
    have h := expNeg128_encloses
      (F128.ofRat_encloses (by decide : 0 < 5618 * 16384) false (a := 625 * (128 * k + 1) * (128 * k + 1))) he0
    convert h using 1; unfold gExp0 gAlpha; congr 1; rw [sfrac_false_div]; push_cast; ring
  have hr0E : r0.Encloses (Real.exp (-gAlpha * (2 * (((128 * k + 2 * (16 * 0) + 1 : Nat) : ℝ) / 128) / 64 + 1 / 4096))) := by
    have h := expNeg128_encloses
      (F128.ofRat_encloses (by decide : 0 < 5618 * 16384) false (a := 625 * (4 * (128 * k + 1) + 4))) hr0
    convert h using 1; unfold gAlpha; congr 1; rw [sfrac_false_div]; push_cast; ring
  have hqE : qExp.Encloses (Real.exp (-2 * gAlpha / 4096)) := by
    have h := expNeg128_encloses (F128.ofRat_encloses (by decide : 0 < 5618 * 4096) false (a := 1250)) hq
    convert h using 1; unfold gAlpha sfrac; norm_num
  have hres := checkTabBlkQuads_sound hstep1 hstep16 hqE 4 0 blk cs0 e0 r0 hcs0E he0E hr0E hok i hi
  simpa only [Nat.mul_zero, Nat.zero_add] using hres

private theorem getTabBlk_cell_spec {k i : Nat} (hk : k < 13) (hi : i < 64) :
    let entry := Nat.land (Nat.shiftRight (getTabBlk k) (i * 256)) MASK256
    let x0 : ℝ := ((128 * k + 2 * i + 1 : Nat) : ℝ) / 128
    let c0 := Nat.land entry TAB_MASK64
    let c1 := Nat.land (Nat.shiftRight entry 64) TAB_MASK64
    let c2 := Nat.land (Nat.shiftRight entry 128) TAB_MASK64
    let c3 := Nat.land (Nat.shiftRight entry 192) TAB_MASK64
    (|n48Val c0| ≤ 4 ∧ |n48Val c0 - gSinc0 x0| ≤ 1 / Q48R) ∧
    (|n48Val c1| ≤ 4 ∧ |n48Val c1 - gSinc1 x0| ≤ 1 / Q48R) ∧
    (|n48Val c2| ≤ 4 ∧ |n48Val c2 - gSinc2 x0 / 2| ≤ 1 / Q48R) ∧
    (|n48Val c3| ≤ 4 ∧ |n48Val c3 - gSinc3 x0 / 6| ≤ 1 / Q48R) := by
  match k, hk with
  | 0, _ => exact checkTabBlk_sound tabBlk0_ok i hi
  | 1, _ => exact checkTabBlk_sound tabBlk1_ok i hi
  | 2, _ => exact checkTabBlk_sound tabBlk2_ok i hi
  | 3, _ => exact checkTabBlk_sound tabBlk3_ok i hi
  | 4, _ => exact checkTabBlk_sound tabBlk4_ok i hi
  | 5, _ => exact checkTabBlk_sound tabBlk5_ok i hi
  | 6, _ => exact checkTabBlk_sound tabBlk6_ok i hi
  | 7, _ => exact checkTabBlk_sound tabBlk7_ok i hi
  | 8, _ => exact checkTabBlk_sound tabBlk8_ok i hi
  | 9, _ => exact checkTabBlk_sound tabBlk9_ok i hi
  | 10, _ => exact checkTabBlk_sound tabBlk10_ok i hi
  | 11, _ => exact checkTabBlk_sound tabBlk11_ok i hi
  | 12, _ => exact checkTabBlk_sound tabBlk12_ok i hi

/-- Provable weight accuracy cap for `evalGaussSincCellQ48`: `2,815,000 / 2^48 ≈ 1.0001 × 10⁻⁸`. -/
def EPS_WEIGHT_TAB48 : Nat := 2815000

private theorem n48Add_val_of_le {x y : Nat} {A B : ℝ}
    (hA : |n48Val x| ≤ A) (hB : |n48Val y| ≤ B) (hAB : A + B ≤ 4096) :
    n48Val (n48Add x y) = n48Val x + n48Val y := by
  apply n48Add_val
  unfold n48Val B48R at hA hB
  have h1 : -(A * Q48R) ≤ (x : ℝ) - (B48 : ℝ) := by
    have := (le_div_iff₀ Q48R_pos).mp (abs_le.mp hA).1; linarith
  have h2 : -(B * Q48R) ≤ (y : ℝ) - (B48 : ℝ) := by
    have := (le_div_iff₀ Q48R_pos).mp (abs_le.mp hB).1; linarith
  have hBQ : (B48 : ℝ) = 4096 * Q48R := by unfold B48 Q48R Q48; norm_num
  have hleR : (B48 : ℝ) ≤ (x : ℝ) + (y : ℝ) := by nlinarith [Q48R_pos]
  exact_mod_cast hleR

theorem evalGaussSincCellQ48_spec {k subIdx dN48 : Nat} {x : ℝ}
    (hk : k < 13) (hsub : subIdx < 64)
    (hxMid : |x - ((128 * k + 2 * subIdx + 1 : Nat) : ℝ) / 128| ≤ 1 / 127)
    (hdErr : |n48Val dN48 - (x - ((128 * k + 2 * subIdx + 1 : Nat) : ℝ) / 128)| ≤ 2 / Q48R) :
    |n48Val (evalGaussSincCellQ48 k subIdx dN48) - gaussSinc (212 / 100) x| ≤
      (EPS_WEIGHT_TAB48 : ℝ) / Q48R := by
  set x0 : ℝ := ((128 * k + 2 * subIdx + 1 : Nat) : ℝ) / 128
  set d : ℝ := x - x0
  set dQ : ℝ := n48Val dN48
  have hcell := getTabBlk_cell_spec hk hsub
  set entry := Nat.land (Nat.shiftRight (getTabBlk k) (subIdx * 256)) MASK256
  set c0 := Nat.land entry TAB_MASK64
  set c1 := Nat.land (Nat.shiftRight entry 64) TAB_MASK64
  set c2 := Nat.land (Nat.shiftRight entry 128) TAB_MASK64
  set c3 := Nat.land (Nat.shiftRight entry 192) TAB_MASK64
  obtain ⟨⟨hc0A, hc0E⟩, ⟨hc1A, hc1E⟩, ⟨hc2A, hc2E⟩, ⟨hc3A, hc3E⟩⟩ := hcell
  have hQ48_ge : (10 ^ 14 : ℝ) ≤ Q48R := by unfold Q48R Q48; norm_num
  have hdQ_abs : |dQ| ≤ 1 / 126 := by
    have htri := abs_sub_abs_le_abs_sub dQ d
    have h2Q : 2 / Q48R ≤ 1 / 126 - 1 / 127 := by
      rw [div_le_iff₀ Q48R_pos]; linarith
    linarith
  have hm3 : |n48Val (n48Mul dN48 c3) - dQ * n48Val c3| ≤ 1 / Q48R :=
    n48Mul_approx (n48Mul_noUnder_of_abs (by nlinarith [abs_nonneg dQ, abs_nonneg (n48Val c3)]))
  have hm3A : |n48Val (n48Mul dN48 c3)| ≤ 1 := by
    have h1 := abs_sub_abs_le_abs_sub (n48Val (n48Mul dN48 c3)) (dQ * n48Val c3)
    rw [abs_mul] at h1
    have h2 : |dQ| * |n48Val c3| ≤ (1 / 126) * 4 := mul_le_mul hdQ_abs hc3A (abs_nonneg _) (by norm_num)
    have h1Q : 1 / Q48R ≤ 1 / 100 := by rw [div_le_iff₀ Q48R_pos]; linarith
    linarith
  set h2 := n48Add c2 (n48Mul dN48 c3)
  have hh2V : n48Val h2 = n48Val c2 + n48Val (n48Mul dN48 c3) :=
    n48Add_val_of_le hc2A hm3A (by norm_num)
  have hh2A : |n48Val h2| ≤ 5 := by
    rw [hh2V]; exact (abs_add_le _ _).trans (by linarith)
  have hm2 : |n48Val (n48Mul dN48 h2) - dQ * n48Val h2| ≤ 1 / Q48R :=
    n48Mul_approx (n48Mul_noUnder_of_abs (by nlinarith [abs_nonneg dQ, abs_nonneg (n48Val h2)]))
  have hm2A : |n48Val (n48Mul dN48 h2)| ≤ 1 := by
    have h1 := abs_sub_abs_le_abs_sub (n48Val (n48Mul dN48 h2)) (dQ * n48Val h2)
    rw [abs_mul] at h1
    have h2b : |dQ| * |n48Val h2| ≤ (1 / 126) * 5 := mul_le_mul hdQ_abs hh2A (abs_nonneg _) (by norm_num)
    have h1Q : 1 / Q48R ≤ 1 / 100 := by rw [div_le_iff₀ Q48R_pos]; linarith
    linarith
  set h1 := n48Add c1 (n48Mul dN48 h2)
  have hh1V : n48Val h1 = n48Val c1 + n48Val (n48Mul dN48 h2) :=
    n48Add_val_of_le hc1A hm2A (by norm_num)
  have hh1A : |n48Val h1| ≤ 5 := by
    rw [hh1V]; exact (abs_add_le _ _).trans (by linarith)
  have hm1 : |n48Val (n48Mul dN48 h1) - dQ * n48Val h1| ≤ 1 / Q48R :=
    n48Mul_approx (n48Mul_noUnder_of_abs (by nlinarith [abs_nonneg dQ, abs_nonneg (n48Val h1)]))
  have hm1A : |n48Val (n48Mul dN48 h1)| ≤ 1 := by
    have h1b := abs_sub_abs_le_abs_sub (n48Val (n48Mul dN48 h1)) (dQ * n48Val h1)
    rw [abs_mul] at h1b
    have h2b : |dQ| * |n48Val h1| ≤ (1 / 126) * 5 := mul_le_mul hdQ_abs hh1A (abs_nonneg _) (by norm_num)
    have h1Q : 1 / Q48R ≤ 1 / 100 := by rw [div_le_iff₀ Q48R_pos]; linarith
    linarith
  have hh0V : n48Val (evalGaussSincCellQ48 k subIdx dN48) = n48Val c0 + n48Val (n48Mul dN48 h1) := by
    unfold evalGaussSincCellQ48 evalTabEntryQ48
    exact n48Add_val_of_le hc0A hm1A (by norm_num)
  -- Compare Horner polynomial `P(dQ)` vs exact Taylor-3 polynomial `T(d)`
  have hHornErr : |n48Val (evalGaussSincCellQ48 k subIdx dN48) -
      (n48Val c0 + n48Val c1 * dQ + n48Val c2 * dQ ^ 2 + n48Val c3 * dQ ^ 3)| ≤ 2 / Q48R := by
    rw [hh0V]
    have hsp : (n48Val c0 + n48Val (n48Mul dN48 h1)) -
        (n48Val c0 + n48Val c1 * dQ + n48Val c2 * dQ ^ 2 + n48Val c3 * dQ ^ 3) =
        (n48Val (n48Mul dN48 h1) - dQ * n48Val h1) +
        dQ * (n48Val (n48Mul dN48 h2) - dQ * n48Val h2) +
        dQ ^ 2 * (n48Val (n48Mul dN48 c3) - dQ * n48Val c3) := by
      rw [hh1V, hh2V]; ring
    rw [hsp]
    have htri1 := abs_add_le
      ((n48Val (n48Mul dN48 h1) - dQ * n48Val h1) + dQ * (n48Val (n48Mul dN48 h2) - dQ * n48Val h2))
      (dQ ^ 2 * (n48Val (n48Mul dN48 c3) - dQ * n48Val c3))
    have htri2 := abs_add_le (n48Val (n48Mul dN48 h1) - dQ * n48Val h1) (dQ * (n48Val (n48Mul dN48 h2) - dQ * n48Val h2))
    rw [abs_mul, abs_pow] at htri1; rw [abs_mul] at htri2
    have h3 : |dQ| * |n48Val (n48Mul dN48 h2) - dQ * n48Val h2| ≤ (1 / 126) * (1 / Q48R) :=
      mul_le_mul hdQ_abs hm2 (abs_nonneg _) (by norm_num)
    have h4 : |dQ| ^ 2 * |n48Val (n48Mul dN48 c3) - dQ * n48Val c3| ≤ (1 / 126) ^ 2 * (1 / Q48R) :=
      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hdQ_abs 2) hm3 (abs_nonneg _) (by norm_num)
    have hqPos : 0 < 1 / Q48R := div_pos one_pos Q48R_pos
    linarith only [htri1, htri2, hm1, h3, h4, hqPos]
  have hCoeffErr : |(n48Val c0 + n48Val c1 * dQ + n48Val c2 * dQ ^ 2 + n48Val c3 * dQ ^ 3) -
      (gSinc0 x0 + gSinc1 x0 * dQ + gSinc2 x0 / 2 * dQ ^ 2 + gSinc3 x0 / 6 * dQ ^ 3)| ≤ 2 / Q48R := by
    have hsp : (n48Val c0 + n48Val c1 * dQ + n48Val c2 * dQ ^ 2 + n48Val c3 * dQ ^ 3) -
        (gSinc0 x0 + gSinc1 x0 * dQ + gSinc2 x0 / 2 * dQ ^ 2 + gSinc3 x0 / 6 * dQ ^ 3) =
        (n48Val c0 - gSinc0 x0) + (n48Val c1 - gSinc1 x0) * dQ +
        (n48Val c2 - gSinc2 x0 / 2) * dQ ^ 2 + (n48Val c3 - gSinc3 x0 / 6) * dQ ^ 3 := by ring
    rw [hsp]
    have ht1 := abs_add_le
      ((n48Val c0 - gSinc0 x0) + (n48Val c1 - gSinc1 x0) * dQ + (n48Val c2 - gSinc2 x0 / 2) * dQ ^ 2)
      ((n48Val c3 - gSinc3 x0 / 6) * dQ ^ 3)
    have ht2 := abs_add_le
      ((n48Val c0 - gSinc0 x0) + (n48Val c1 - gSinc1 x0) * dQ)
      ((n48Val c2 - gSinc2 x0 / 2) * dQ ^ 2)
    have ht3 := abs_add_le (n48Val c0 - gSinc0 x0) ((n48Val c1 - gSinc1 x0) * dQ)
    rw [abs_mul, abs_pow] at ht1 ht2; rw [abs_mul] at ht3
    have hm1' : |n48Val c1 - gSinc1 x0| * |dQ| ≤ (1 / Q48R) * (1 / 126) :=
      mul_le_mul hc1E hdQ_abs (abs_nonneg _) (div_nonneg zero_le_one Q48R_pos.le)
    have hm2' : |n48Val c2 - gSinc2 x0 / 2| * |dQ| ^ 2 ≤ (1 / Q48R) * (1 / 126) ^ 2 :=
      mul_le_mul hc2E (pow_le_pow_left₀ (abs_nonneg _) hdQ_abs 2) (sq_nonneg _) (div_nonneg zero_le_one Q48R_pos.le)
    have hm3' : |n48Val c3 - gSinc3 x0 / 6| * |dQ| ^ 3 ≤ (1 / Q48R) * (1 / 126) ^ 3 :=
      mul_le_mul hc3E (pow_le_pow_left₀ (abs_nonneg _) hdQ_abs 3) (pow_nonneg (abs_nonneg _) 3) (div_nonneg zero_le_one Q48R_pos.le)
    have hqPos : 0 < 1 / Q48R := div_pos one_pos Q48R_pos
    linarith only [ht1, ht2, ht3, hc0E, hm1', hm2', hm3', hqPos]
  have hdDiffErr : |(gSinc0 x0 + gSinc1 x0 * dQ + gSinc2 x0 / 2 * dQ ^ 2 + gSinc3 x0 / 6 * dQ ^ 3) -
      (gSinc0 x0 + gSinc1 x0 * d + gSinc2 x0 / 2 * d ^ 2 + gSinc3 x0 / 6 * d ^ 3)| ≤ 16 / Q48R := by
    have hsp : (gSinc0 x0 + gSinc1 x0 * dQ + gSinc2 x0 / 2 * dQ ^ 2 + gSinc3 x0 / 6 * dQ ^ 3) -
        (gSinc0 x0 + gSinc1 x0 * d + gSinc2 x0 / 2 * d ^ 2 + gSinc3 x0 / 6 * d ^ 3) =
        (dQ - d) * (gSinc1 x0 + gSinc2 x0 / 2 * (dQ + d) + gSinc3 x0 / 6 * (dQ ^ 2 + dQ * d + d ^ 2)) := by ring
    rw [hsp, abs_mul]
    have hg1 : |gSinc1 x0| ≤ 5 := by
      have := abs_sub_abs_le_abs_sub (gSinc1 x0) (n48Val c1); rw [abs_sub_comm] at hc1E
      have h1Q : 1 / Q48R ≤ 1 := by rw [div_le_one Q48R_pos]; linarith
      linarith
    have hg2 : |gSinc2 x0 / 2| ≤ 5 := by
      have := abs_sub_abs_le_abs_sub (gSinc2 x0 / 2) (n48Val c2); rw [abs_sub_comm] at hc2E
      have h1Q : 1 / Q48R ≤ 1 := by rw [div_le_one Q48R_pos]; linarith
      linarith
    have hg3 : |gSinc3 x0 / 6| ≤ 5 := by
      have := abs_sub_abs_le_abs_sub (gSinc3 x0 / 6) (n48Val c3); rw [abs_sub_comm] at hc3E
      have h1Q : 1 / Q48R ≤ 1 := by rw [div_le_one Q48R_pos]; linarith
      linarith
    have hfac : |gSinc1 x0 + gSinc2 x0 / 2 * (dQ + d) + gSinc3 x0 / 6 * (dQ ^ 2 + dQ * d + d ^ 2)| ≤ 8 := by
      have h1 := abs_add_le (gSinc1 x0 + gSinc2 x0 / 2 * (dQ + d)) (gSinc3 x0 / 6 * (dQ ^ 2 + dQ * d + d ^ 2))
      have h2 := abs_add_le (gSinc1 x0) (gSinc2 x0 / 2 * (dQ + d))
      rw [abs_mul] at h1 h2
      have hd1 : |dQ + d| ≤ 1 / 60 := (abs_add_le _ _).trans (by linarith)
      have hd2 : |dQ ^ 2 + dQ * d + d ^ 2| ≤ 1 / 5000 := by
        have ha := abs_add_le (dQ ^ 2 + dQ * d) (d ^ 2)
        have hb := abs_add_le (dQ ^ 2) (dQ * d)
        rw [abs_pow] at ha; rw [abs_pow, abs_mul] at hb
        nlinarith [abs_nonneg dQ, abs_nonneg d]
      have hmA : |gSinc2 x0 / 2| * |dQ + d| ≤ 5 * (1 / 60) := mul_le_mul hg2 hd1 (abs_nonneg _) (by norm_num)
      have hmB : |gSinc3 x0 / 6| * |dQ ^ 2 + dQ * d + d ^ 2| ≤ 5 * (1 / 5000) :=
        mul_le_mul hg3 hd2 (abs_nonneg _) (by norm_num)
      linarith
    have hmul := mul_le_mul hdErr hfac (abs_nonneg _) (by positivity)
    linarith
  have hTay : |gaussSinc (212 / 100) x -
      (gSinc0 x0 + gSinc1 x0 * d + gSinc2 x0 / 2 * d ^ 2 + gSinc3 x0 / 6 * d ^ 3)| ≤
      (40 / 24 : ℝ) * (1 / 127 : ℝ) ^ 4 := by
    have h := gSinc_taylor3_err x0 d
    rw [show x0 + d = x by dsimp only [d]; ring] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hxMid 4) (by norm_num))
  have hTayQ48 : (40 / 24 : ℝ) * (1 / 127 : ℝ) ^ 4 + 20 / Q48R ≤ (EPS_WEIGHT_TAB48 : ℝ) / Q48R := by
    unfold EPS_WEIGHT_TAB48 Q48R Q48; norm_num
  have htri1 := abs_sub_le (n48Val (evalGaussSincCellQ48 k subIdx dN48))
    (n48Val c0 + n48Val c1 * dQ + n48Val c2 * dQ ^ 2 + n48Val c3 * dQ ^ 3) (gaussSinc (212 / 100) x)
  have htri2 := abs_sub_le (n48Val c0 + n48Val c1 * dQ + n48Val c2 * dQ ^ 2 + n48Val c3 * dQ ^ 3)
    (gSinc0 x0 + gSinc1 x0 * dQ + gSinc2 x0 / 2 * dQ ^ 2 + gSinc3 x0 / 6 * dQ ^ 3) (gaussSinc (212 / 100) x)
  have htri3 := abs_sub_le (gSinc0 x0 + gSinc1 x0 * dQ + gSinc2 x0 / 2 * dQ ^ 2 + gSinc3 x0 / 6 * dQ ^ 3)
    (gSinc0 x0 + gSinc1 x0 * d + gSinc2 x0 / 2 * d ^ 2 + gSinc3 x0 / 6 * d ^ 3) (gaussSinc (212 / 100) x)
  rw [abs_sub_comm] at hTay
  linarith

lemma gaussSinc_neg (σ x : ℝ) : gaussSinc σ (-x) = gaussSinc σ x := by
  unfold gaussSinc sincPi Real.sinc
  by_cases hx : Real.pi * x = 0
  · have hnx : Real.pi * (-x) = 0 := by linarith
    simp [hx, hnx]
  · have hnx : Real.pi * (-x) ≠ 0 := by intro h; apply hx; linarith
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnx), ite_eq_right_iff.mpr (fun h => absurd h hx)]
    have hs : Real.sin (Real.pi * (-x)) / (Real.pi * (-x)) = Real.sin (Real.pi * x) / (Real.pi * x) := by
      rw [mul_neg, Real.sin_neg, neg_div_neg_eq]
    rw [hs]; congr 2; ring

lemma evalWeights26Q48_len (uFrac48 : Nat) : (evalWeights26Q48 uFrac48).length = 26 := by
  unfold evalWeights26Q48
  split_ifs <;> rfl

/-- Exact soundness of `evalWeights26Q48`: for ANY `u : ℝ` whose fractional part `u - ⌊u⌋`
    is approximated by `uFrac48 / 2^48` within `1 / Q48R` (`uFrac48 < 2^48`), ALL 26 taps
    `j < 26` match `gaussSinc (212/100) (u - stencilIdx 13 u j)` within `EPS_WEIGHT_TAB48 / Q48R`! -/
theorem evalWeights26Q48_spec {u : ℝ} {uFrac48 : Nat}
    (huLt : uFrac48 < Q48)
    (huErr : |(uFrac48 : ℝ) / Q48R - (u - (⌊u⌋ : ℝ))| ≤ 1 / Q48R) :
    ∀ (j : Nat) (hj : j < 26),
      |n48Val ((evalWeights26Q48 uFrac48)[j]'(by rw [evalWeights26Q48_len]; exact hj)) -
        gaussSinc (212 / 100) (u - (stencilIdx 13 u j : ℝ))| ≤
        (EPS_WEIGHT_TAB48 : ℝ) / Q48R := by
  set f : ℝ := u - (⌊u⌋ : ℝ)
  have hf0 : 0 ≤ f := sub_nonneg.mpr (Int.floor_le u)
  have hf1 : f < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one u)
  have hCellFromFrac : ∀ (v : Nat) (y : ℝ) (k : Nat),
      v < Q48 → k < 13 → |(v : ℝ) / Q48R - y| ≤ 1 / Q48R →
      |n48Val (evalGaussSincCellQ48 k (Nat.shiftRight v 42)
          (Nat.sub (Nat.add B48 (Nat.land v ((1 <<< 42) - 1))) (1 <<< 41))) -
        gaussSinc (212 / 100) ((k : ℝ) + y)| ≤ (EPS_WEIGHT_TAB48 : ℝ) / Q48R := by
    intro v y k hvLt hk hyErr
    set sub := Nat.shiftRight v 42
    set rem := Nat.land v ((1 <<< 42) - 1)
    set dN := Nat.sub (Nat.add B48 rem) (1 <<< 41)
    have hsubEq : sub = v / 2 ^ 42 := nat_shiftRight_div v 42
    have hremEq : rem = v % 2 ^ 42 := by
      dsimp only [rem]; rw [show (1 <<< 42) - 1 = 2 ^ 42 - 1 by decide, nat_land_mask]
    have hsubLt : sub < 64 := by
      rw [hsubEq]; exact Nat.div_lt_of_lt_mul (hvLt.trans_eq (by unfold Q48; decide))
    have hremLt : rem < 2 ^ 42 := by rw [hremEq]; exact Nat.mod_lt _ (by positivity)
    have hdecomp : v = sub * 2 ^ 42 + rem := by
      rw [hsubEq, hremEq, mul_comm]; exact (Nat.div_add_mod v (2 ^ 42)).symm
    have hBge : (1 <<< 41) ≤ B48 + rem := by
      have : (1 <<< 41) ≤ B48 := by unfold B48; decide
      omega
    have hdVal : n48Val dN = (rem : ℝ) / Q48R - 1 / 128 := by
      unfold n48Val B48R dN
      rw [nat_sub_eq, nat_add_eq, Nat.cast_sub hBge, Nat.cast_add]
      have h1 : (((1 <<< 41 : Nat) : ℝ) / Q48R) = 1 / 128 := by unfold Q48R Q48; norm_num
      have h2 : ((B48 : ℝ) + (rem : ℝ) - ((1 <<< 41 : Nat) : ℝ) - (B48 : ℝ)) / Q48R =
          (rem : ℝ) / Q48R - ((1 <<< 41 : Nat) : ℝ) / Q48R := by ring
      rw [h2, h1]
    have hvEq : (v : ℝ) / Q48R = ((2 * sub + 1 : Nat) : ℝ) / 128 + n48Val dN := by
      rw [hdVal, hdecomp]; push_cast; ring
    have hmidEq : ((128 * k + 2 * sub + 1 : Nat) : ℝ) / 128 = (k : ℝ) + ((2 * sub + 1 : Nat) : ℝ) / 128 := by
      push_cast; ring
    have hdAbs : |n48Val dN| ≤ 1 / 128 := by
      rw [hdVal, abs_le]
      have hremR : (rem : ℝ) ≤ (2 ^ 42 : ℝ) := by exact_mod_cast hremLt.le
      have hdiv : (rem : ℝ) / Q48R ≤ 1 / 64 := by
        rw [div_le_iff₀ Q48R_pos]; unfold Q48R Q48 at *; norm_num at *; linarith
      exact ⟨by linarith [div_nonneg (Nat.cast_nonneg rem) Q48R_pos.le], by linarith⟩
    have hdErr : |n48Val dN - (((k : ℝ) + y) - ((128 * k + 2 * sub + 1 : Nat) : ℝ) / 128)| ≤ 2 / Q48R := by
      rw [hmidEq]
      have hsp : n48Val dN - ((k : ℝ) + y - ((k : ℝ) + ((2 * sub + 1 : Nat) : ℝ) / 128)) =
          (v : ℝ) / Q48R - y := by rw [hvEq]; ring
      rw [hsp]; linarith [div_pos one_pos Q48R_pos]
    have hxMid : |((k : ℝ) + y) - ((128 * k + 2 * sub + 1 : Nat) : ℝ) / 128| ≤ 1 / 127 := by
      rw [hmidEq]
      have hsp : (k : ℝ) + y - ((k : ℝ) + ((2 * sub + 1 : Nat) : ℝ) / 128) =
          n48Val dN - ((v : ℝ) / Q48R - y) := by rw [hvEq]; ring
      rw [hsp]
      have h1Q : 1 / Q48R ≤ 1 / 127 - 1 / 128 := by
        rw [div_le_iff₀ Q48R_pos]; unfold Q48R Q48; norm_num
      have htri := abs_sub (n48Val dN) ((v : ℝ) / Q48R - y)
      linarith
    exact evalGaussSincCellQ48_spec hk hsubLt hxMid hdErr
  have hEdge : ∀ (k : Nat), k < 13 → uFrac48 = 0 →
      |n48Val (evalGaussSincCellQ48 k 63 (Nat.add B48 (1 <<< 41))) -
        gaussSinc (212 / 100) ((k : ℝ) + (1 - f))| ≤ (EPS_WEIGHT_TAB48 : ℝ) / Q48R := by
    intro k hk hu0
    have hfErr : |f| ≤ 1 / Q48R := by
      subst hu0; simpa [zero_div, zero_sub, abs_neg] using huErr
    have hmidEq : ((128 * k + 2 * 63 + 1 : Nat) : ℝ) / 128 = (k : ℝ) + 1 - 1 / 128 := by push_cast; ring
    have hdEdgeV : n48Val (Nat.add B48 (1 <<< 41)) = 1 / 128 := by
      unfold n48Val B48R; rw [nat_add_eq, Nat.cast_add, add_sub_cancel_left]
      unfold Q48R Q48; norm_num
    have hsp : ((k : ℝ) + (1 - f)) - ((128 * k + 2 * 63 + 1 : Nat) : ℝ) / 128 = 1 / 128 - f := by
      rw [hmidEq]; ring
    have hxMid : |((k : ℝ) + (1 - f)) - ((128 * k + 2 * 63 + 1 : Nat) : ℝ) / 128| ≤ 1 / 127 := by
      rw [hsp]
      have h1Q : 1 / Q48R ≤ 1 / 127 - 1 / 128 := by
        rw [div_le_iff₀ Q48R_pos]; unfold Q48R Q48; norm_num
      have htri := (abs_sub (1 / 128 : ℝ) f).trans (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 128)])
      linarith
    have hdErr : |n48Val (Nat.add B48 (1 <<< 41)) -
        (((k : ℝ) + (1 - f)) - ((128 * k + 2 * 63 + 1 : Nat) : ℝ) / 128)| ≤ 2 / Q48R := by
      rw [hdEdgeV, hsp, show (1 / 128 : ℝ) - (1 / 128 - f) = f by ring]
      linarith [div_pos one_pos Q48R_pos]
    exact evalGaussSincCellQ48_spec hk (by decide) hxMid hdErr
  have hArgEq : ∀ j : Nat, u - (stencilIdx 13 u j : ℝ) = f + (12 : ℝ) - (j : ℝ) := by
    intro j; simp only [stencilIdx, f]; push_cast; ring
  intro j hj
  rw [hArgEq j]
  unfold evalWeights26Q48
  by_cases h0 : uFrac48 = 0
  · have hbeq : Nat.beq uFrac48 0 = true := Nat.beq_eq.mpr h0
    simp only [hbeq, ↓reduceIte]
    match j, hj with
    | 0, _  => simpa [show f + 12 - (0 : ℝ) = (12 : Nat) + f by norm_num; ring] using hCellFromFrac uFrac48 f 12 huLt (by decide) huErr
    | 1, _  => simpa [show f + 12 - (1 : ℝ) = (11 : Nat) + f by norm_num; ring] using hCellFromFrac uFrac48 f 11 huLt (by decide) huErr
    | 2, _  => simpa [show f + 12 - (2 : ℝ) = (10 : Nat) + f by norm_num; ring] using hCellFromFrac uFrac48 f 10 huLt (by decide) huErr
    | 3, _  => simpa [show f + 12 - (3 : ℝ) = (9 : Nat) + f by norm_num; ring] using hCellFromFrac uFrac48 f 9 huLt (by decide) huErr
    | 4, _  => simpa [show f + 12 - (4 : ℝ) = (8 : Nat) + f by norm_num; ring] using hCellFromFrac uFrac48 f 8 huLt (by decide) huErr
    | 5, _  => simpa [show f + 12 - (5 : ℝ) = (7 : Nat) + f by norm_num; ring] using hCellFromFrac uFrac48 f 7 huLt (by decide) huErr
    | 6, _  => simpa [show f + 12 - (6 : ℝ) = (6 : Nat) + f by norm_num; ring] using hCellFromFrac uFrac48 f 6 huLt (by decide) huErr
    | 7, _  => simpa [show f + 12 - (7 : ℝ) = (5 : Nat) + f by norm_num; ring] using hCellFromFrac uFrac48 f 5 huLt (by decide) huErr
    | 8, _  => simpa [show f + 12 - (8 : ℝ) = (4 : Nat) + f by norm_num; ring] using hCellFromFrac uFrac48 f 4 huLt (by decide) huErr
    | 9, _  => simpa [show f + 12 - (9 : ℝ) = (3 : Nat) + f by norm_num; ring] using hCellFromFrac uFrac48 f 3 huLt (by decide) huErr
    | 10, _ => simpa [show f + 12 - (10 : ℝ) = (2 : Nat) + f by norm_num; ring] using hCellFromFrac uFrac48 f 2 huLt (by decide) huErr
    | 11, _ => simpa [show f + 12 - (11 : ℝ) = (1 : Nat) + f by norm_num; ring] using hCellFromFrac uFrac48 f 1 huLt (by decide) huErr
    | 12, _ => simpa [show f + 12 - (12 : ℝ) = (0 : Nat) + f by push_cast; ring] using hCellFromFrac uFrac48 f 0 huLt (by decide) huErr
    | 13, _ => rw [← gaussSinc_neg]; simpa [show -(f + 12 - (13 : ℝ)) = (0 : Nat) + (1 - f) by norm_num; ring] using hEdge 0 (by decide) h0
    | 14, _ => rw [← gaussSinc_neg]; simpa [show -(f + 12 - (14 : ℝ)) = (1 : Nat) + (1 - f) by norm_num; ring] using hEdge 1 (by decide) h0
    | 15, _ => rw [← gaussSinc_neg]; simpa [show -(f + 12 - (15 : ℝ)) = (2 : Nat) + (1 - f) by norm_num; ring] using hEdge 2 (by decide) h0
    | 16, _ => rw [← gaussSinc_neg]; simpa [show -(f + 12 - (16 : ℝ)) = (3 : Nat) + (1 - f) by norm_num; ring] using hEdge 3 (by decide) h0
    | 17, _ => rw [← gaussSinc_neg]; simpa [show -(f + 12 - (17 : ℝ)) = (4 : Nat) + (1 - f) by norm_num; ring] using hEdge 4 (by decide) h0
    | 18, _ => rw [← gaussSinc_neg]; simpa [show -(f + 12 - (18 : ℝ)) = (5 : Nat) + (1 - f) by norm_num; ring] using hEdge 5 (by decide) h0
    | 19, _ => rw [← gaussSinc_neg]; simpa [show -(f + 12 - (19 : ℝ)) = (6 : Nat) + (1 - f) by norm_num; ring] using hEdge 6 (by decide) h0
    | 20, _ => rw [← gaussSinc_neg]; simpa [show -(f + 12 - (20 : ℝ)) = (7 : Nat) + (1 - f) by norm_num; ring] using hEdge 7 (by decide) h0
    | 21, _ => rw [← gaussSinc_neg]; simpa [show -(f + 12 - (21 : ℝ)) = (8 : Nat) + (1 - f) by norm_num; ring] using hEdge 8 (by decide) h0
    | 22, _ => rw [← gaussSinc_neg]; simpa [show -(f + 12 - (22 : ℝ)) = (9 : Nat) + (1 - f) by norm_num; ring] using hEdge 9 (by decide) h0
    | 23, _ => rw [← gaussSinc_neg]; simpa [show -(f + 12 - (23 : ℝ)) = (10 : Nat) + (1 - f) by norm_num; ring] using hEdge 10 (by decide) h0
    | 24, _ => rw [← gaussSinc_neg]; simpa [show -(f + 12 - (24 : ℝ)) = (11 : Nat) + (1 - f) by norm_num; ring] using hEdge 11 (by decide) h0
    | 25, _ => rw [← gaussSinc_neg]; simpa [show -(f + 12 - (25 : ℝ)) = (12 : Nat) + (1 - f) by norm_num; ring] using hEdge 12 (by decide) h0
    | _ + 26, hj => exact absurd hj (by omega)
  · have hbeq : Nat.beq uFrac48 0 = false := Bool.eq_false_iff.mpr (fun h => h0 (Nat.beq_eq.mp h))
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    have huNegLt : Nat.sub Q48 uFrac48 < Q48 := by rw [nat_sub_eq]; omega
    have huNegErr : |((Nat.sub Q48 uFrac48 : Nat) : ℝ) / Q48R - (1 - f)| ≤ 1 / Q48R := by
      rw [nat_sub_eq, Nat.cast_sub huLt.le, sub_div, show (Q48 : ℝ) = Q48R by rfl, div_self Q48R_pos.ne']
      rw [show 1 - (uFrac48 : ℝ) / Q48R - (1 - f) = -((uFrac48 : ℝ) / Q48R - f) by ring, abs_neg]
      exact huErr
    match j, hj with
    | 0, _  => simpa [show f + 12 - (0 : ℝ) = (12 : Nat) + f by norm_num; ring] using hCellFromFrac uFrac48 f 12 huLt (by decide) huErr
    | 1, _  => simpa [show f + 12 - (1 : ℝ) = (11 : Nat) + f by norm_num; ring] using hCellFromFrac uFrac48 f 11 huLt (by decide) huErr
    | 2, _  => simpa [show f + 12 - (2 : ℝ) = (10 : Nat) + f by norm_num; ring] using hCellFromFrac uFrac48 f 10 huLt (by decide) huErr
    | 3, _  => simpa [show f + 12 - (3 : ℝ) = (9 : Nat) + f by norm_num; ring] using hCellFromFrac uFrac48 f 9 huLt (by decide) huErr
    | 4, _  => simpa [show f + 12 - (4 : ℝ) = (8 : Nat) + f by norm_num; ring] using hCellFromFrac uFrac48 f 8 huLt (by decide) huErr
    | 5, _  => simpa [show f + 12 - (5 : ℝ) = (7 : Nat) + f by norm_num; ring] using hCellFromFrac uFrac48 f 7 huLt (by decide) huErr
    | 6, _  => simpa [show f + 12 - (6 : ℝ) = (6 : Nat) + f by norm_num; ring] using hCellFromFrac uFrac48 f 6 huLt (by decide) huErr
    | 7, _  => simpa [show f + 12 - (7 : ℝ) = (5 : Nat) + f by norm_num; ring] using hCellFromFrac uFrac48 f 5 huLt (by decide) huErr
    | 8, _  => simpa [show f + 12 - (8 : ℝ) = (4 : Nat) + f by norm_num; ring] using hCellFromFrac uFrac48 f 4 huLt (by decide) huErr
    | 9, _  => simpa [show f + 12 - (9 : ℝ) = (3 : Nat) + f by norm_num; ring] using hCellFromFrac uFrac48 f 3 huLt (by decide) huErr
    | 10, _ => simpa [show f + 12 - (10 : ℝ) = (2 : Nat) + f by norm_num; ring] using hCellFromFrac uFrac48 f 2 huLt (by decide) huErr
    | 11, _ => simpa [show f + 12 - (11 : ℝ) = (1 : Nat) + f by norm_num; ring] using hCellFromFrac uFrac48 f 1 huLt (by decide) huErr
    | 12, _ => simpa [show f + 12 - (12 : ℝ) = (0 : Nat) + f by push_cast; ring] using hCellFromFrac uFrac48 f 0 huLt (by decide) huErr
    | 13, _ => rw [← gaussSinc_neg]; simpa [show -(f + 12 - (13 : ℝ)) = (0 : Nat) + (1 - f) by norm_num; ring] using hCellFromFrac (Nat.sub Q48 uFrac48) (1 - f) 0 huNegLt (by decide) huNegErr
    | 14, _ => rw [← gaussSinc_neg]; simpa [show -(f + 12 - (14 : ℝ)) = (1 : Nat) + (1 - f) by norm_num; ring] using hCellFromFrac (Nat.sub Q48 uFrac48) (1 - f) 1 huNegLt (by decide) huNegErr
    | 15, _ => rw [← gaussSinc_neg]; simpa [show -(f + 12 - (15 : ℝ)) = (2 : Nat) + (1 - f) by norm_num; ring] using hCellFromFrac (Nat.sub Q48 uFrac48) (1 - f) 2 huNegLt (by decide) huNegErr
    | 16, _ => rw [← gaussSinc_neg]; simpa [show -(f + 12 - (16 : ℝ)) = (3 : Nat) + (1 - f) by norm_num; ring] using hCellFromFrac (Nat.sub Q48 uFrac48) (1 - f) 3 huNegLt (by decide) huNegErr
    | 17, _ => rw [← gaussSinc_neg]; simpa [show -(f + 12 - (17 : ℝ)) = (4 : Nat) + (1 - f) by norm_num; ring] using hCellFromFrac (Nat.sub Q48 uFrac48) (1 - f) 4 huNegLt (by decide) huNegErr
    | 18, _ => rw [← gaussSinc_neg]; simpa [show -(f + 12 - (18 : ℝ)) = (5 : Nat) + (1 - f) by norm_num; ring] using hCellFromFrac (Nat.sub Q48 uFrac48) (1 - f) 5 huNegLt (by decide) huNegErr
    | 19, _ => rw [← gaussSinc_neg]; simpa [show -(f + 12 - (19 : ℝ)) = (6 : Nat) + (1 - f) by norm_num; ring] using hCellFromFrac (Nat.sub Q48 uFrac48) (1 - f) 6 huNegLt (by decide) huNegErr
    | 20, _ => rw [← gaussSinc_neg]; simpa [show -(f + 12 - (20 : ℝ)) = (7 : Nat) + (1 - f) by norm_num; ring] using hCellFromFrac (Nat.sub Q48 uFrac48) (1 - f) 7 huNegLt (by decide) huNegErr
    | 21, _ => rw [← gaussSinc_neg]; simpa [show -(f + 12 - (21 : ℝ)) = (8 : Nat) + (1 - f) by norm_num; ring] using hCellFromFrac (Nat.sub Q48 uFrac48) (1 - f) 8 huNegLt (by decide) huNegErr
    | 22, _ => rw [← gaussSinc_neg]; simpa [show -(f + 12 - (22 : ℝ)) = (9 : Nat) + (1 - f) by norm_num; ring] using hCellFromFrac (Nat.sub Q48 uFrac48) (1 - f) 9 huNegLt (by decide) huNegErr
    | 23, _ => rw [← gaussSinc_neg]; simpa [show -(f + 12 - (23 : ℝ)) = (10 : Nat) + (1 - f) by norm_num; ring] using hCellFromFrac (Nat.sub Q48 uFrac48) (1 - f) 10 huNegLt (by decide) huNegErr
    | 24, _ => rw [← gaussSinc_neg]; simpa [show -(f + 12 - (24 : ℝ)) = (11 : Nat) + (1 - f) by norm_num; ring] using hCellFromFrac (Nat.sub Q48 uFrac48) (1 - f) 11 huNegLt (by decide) huNegErr
    | 25, _ => rw [← gaussSinc_neg]; simpa [show -(f + 12 - (25 : ℝ)) = (12 : Nat) + (1 - f) by norm_num; ring] using hCellFromFrac (Nat.sub Q48 uFrac48) (1 - f) 12 huNegLt (by decide) huNegErr
    | _ + 26, hj => exact absurd hj (by omega)

end TabVerify

/-! ### 4. Window-Amortized `SincWindowAnchor` (Verified ONCE per Window in `F128`) -/

section WindowAnchor

private lemma taylor2_nonneg_on {f0 f1 f2 f3 : ℝ → ℝ} {M x0 d : ℝ}
    (hd0 : ∀ x, x0 ≤ x → HasDerivAt f0 (f1 x) x)
    (hd1 : ∀ x, x0 ≤ x → HasDerivAt f1 (f2 x) x)
    (hd2 : ∀ x, x0 ≤ x → HasDerivAt f2 (f3 x) x)
    (hM : ∀ x, x0 ≤ x → |f3 x| ≤ M) (hd : 0 ≤ d) :
    |f0 (x0 + d) - (f0 x0 + f1 x0 * d + f2 x0 / 2 * d ^ 2)| ≤ M / 6 * d ^ 3 := by
  have step : ∀ (φ ψ : ℝ → ℝ) (C : ℝ) (k : ℕ),
      φ 0 = 0 → (∀ t, 0 ≤ t → HasDerivAt φ (ψ t) t) →
      (∀ t, 0 ≤ t → |ψ t| ≤ C * t ^ k) →
      ∀ t, 0 ≤ t → |φ t| ≤ C / ((k : ℝ) + 1) * t ^ (k + 1) := by
    intro φ ψ C k hφ0 hφd hψ t ht
    have hupper : ∀ s, 0 ≤ s → φ s ≤ C / ((k : ℝ) + 1) * s ^ (k + 1) := by
      intro s hs
      set g : ℝ → ℝ := fun u => C / ((k : ℝ) + 1) * u ^ (k + 1) - φ u
      have hgD : ∀ u, 0 ≤ u → HasDerivAt g (C * u ^ k - ψ u) u := by
        intro u hu
        have hp : HasDerivAt (fun v : ℝ => C / ((k : ℝ) + 1) * v ^ (k + 1)) (C * u ^ k) u := by
          have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
          exact ((hasDerivAt_pow (k + 1) u).const_mul (C / ((k : ℝ) + 1))).congr_deriv (by push_cast; field_simp [hk1])
        exact hp.sub (hφd u hu)
      have hmono : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun u hu => (hgD u hu).continuousAt.continuousWithinAt)
          (fun u hu => (hgD u (interior_subset hu)).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            rw [interior_Ici] at hu; rw [(hgD u hu.le).deriv]
            linarith [(abs_le.mp (hψ u hu.le)).2])
      have h0s := hmono (le_refl (0 : ℝ)) hs hs
      dsimp only [g] at h0s
      rw [zero_pow (Nat.succ_ne_zero k), mul_zero, hφ0, sub_zero] at h0s
      linarith
    have hlower : ∀ s, 0 ≤ s → -(C / ((k : ℝ) + 1) * s ^ (k + 1)) ≤ φ s := by
      intro s hs
      set g : ℝ → ℝ := fun u => C / ((k : ℝ) + 1) * u ^ (k + 1) + φ u
      have hgD : ∀ u, 0 ≤ u → HasDerivAt g (C * u ^ k + ψ u) u := by
        intro u hu
        have hp : HasDerivAt (fun v : ℝ => C / ((k : ℝ) + 1) * v ^ (k + 1)) (C * u ^ k) u := by
          have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
          exact ((hasDerivAt_pow (k + 1) u).const_mul (C / ((k : ℝ) + 1))).congr_deriv (by push_cast; field_simp [hk1])
        exact hp.add (hφd u hu)
      have hmono : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun u hu => (hgD u hu).continuousAt.continuousWithinAt)
          (fun u hu => (hgD u (interior_subset hu)).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            rw [interior_Ici] at hu; rw [(hgD u hu.le).deriv]
            linarith [(abs_le.mp (hψ u hu.le)).1])
      have h0s := hmono (le_refl (0 : ℝ)) hs hs
      dsimp only [g] at h0s
      rw [zero_pow (Nat.succ_ne_zero k), mul_zero, hφ0, add_zero] at h0s
      linarith
    exact abs_le.mpr ⟨hlower t ht, hupper t ht⟩
  have hr2 : ∀ t, 0 ≤ t → |f2 (x0 + t) - f2 x0| ≤ M * t ^ 1 := by
    intro t ht
    have h := step (fun u => f2 (x0 + u) - f2 x0) (fun u => f3 (x0 + u)) M 0
      (by simp)
      (fun u hu => by simpa using ((hd2 (x0 + u) (by linarith)).comp u ((hasDerivAt_id u).const_add x0)).sub_const (f2 x0))
      (fun u hu => by simpa using hM (x0 + u) (by linarith)) t ht
    simpa using h
  have hr1 : ∀ t, 0 ≤ t → |f1 (x0 + t) - f1 x0 - f2 x0 * t| ≤ (M / 2) * t ^ 2 := by
    intro t ht
    have h := step (fun u => f1 (x0 + u) - f1 x0 - f2 x0 * u) (fun u => f2 (x0 + u) - f2 x0) M 1
      (by simp)
      (fun u hu => by
        have ha : HasDerivAt (fun v => f1 (x0 + v) - f1 x0) (f2 (x0 + u)) u := by
          simpa using ((hd1 (x0 + u) (by linarith)).comp u ((hasDerivAt_id u).const_add x0)).sub_const (f1 x0)
        have hb : HasDerivAt (fun v => f2 x0 * v) (f2 x0) u := by simpa using (hasDerivAt_id u).const_mul (f2 x0)
        exact ha.sub hb)
      hr2 t ht
    have hrew : M / ((1 : ℕ) + 1 : ℝ) * t ^ (1 + 1) = (M / 2) * t ^ 2 := by norm_num
    rwa [hrew] at h
  have hr0 := step (fun u => f0 (x0 + u) - (f0 x0 + f1 x0 * u + f2 x0 / 2 * u ^ 2))
    (fun u => f1 (x0 + u) - f1 x0 - f2 x0 * u) (M / 2) 2
    (by simp)
    (fun u hu => by
      have ha : HasDerivAt (fun v => f0 (x0 + v)) (f1 (x0 + u)) u := by
        simpa [Function.comp_def] using (hd0 (x0 + u) (by linarith)).comp u ((hasDerivAt_id u).const_add x0)
      have hb : HasDerivAt (fun v => f0 x0 + f1 x0 * v + f2 x0 / 2 * v ^ 2) (f1 x0 + f2 x0 * u) u := by
        have h1 : HasDerivAt (fun v => f1 x0 * v) (f1 x0) u := by simpa using (hasDerivAt_id u).const_mul (f1 x0)
        have h2 : HasDerivAt (fun v => f2 x0 / 2 * v ^ 2) (f2 x0 * u) u :=
          ((hasDerivAt_pow 2 u).const_mul (f2 x0 / 2)).congr_deriv (by ring)
        exact (h1.const_add (f0 x0)).add h2
      exact (ha.sub hb).congr_deriv (by ring))
    hr1 d hd
  have hrew : (M / 2) / ((2 : ℕ) + 1 : ℝ) * d ^ (2 + 1) = M / 6 * d ^ 3 := by push_cast; ring
  rwa [hrew] at hr0

private lemma hardyZErrorBoundRS₀_antitone {t1 t2 : ℝ} (ht1 : 0 < t1) (hle : t1 ≤ t2) :
    hardyZErrorBoundRS₀ t2 ≤ hardyZErrorBoundRS₀ t1 := by
  unfold hardyZErrorBoundRS₀ hardyZErrorBoundRS
  have hdiv : t1 / (2 * Real.pi) ≤ t2 / (2 * Real.pi) :=
    div_le_div_of_nonneg_right hle (by positivity)
  have hpos : 0 < t1 / (2 * Real.pi) := by positivity
  have h1 : (t2 / (2 * Real.pi)) ^ (-(5 / 4) : ℝ) ≤ (t1 / (2 * Real.pi)) ^ (-(5 / 4) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hpos hdiv (by norm_num)
  have h2 : (t2 / (2 * Real.pi)) ^ (-(15 / 4) : ℝ) ≤ (t1 / (2 * Real.pi)) ^ (-(15 / 4) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hpos hdiv (by norm_num)
  have h3 : (t2 / (2 * Real.pi)) ^ (-(3 / 4) : ℝ) ≤ (t1 / (2 * Real.pi)) ^ (-(3 / 4) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hpos hdiv (by norm_num)
  linarith

private lemma half_t_log_taylor2 {t0 dt : ℝ} (ht0 : 0 < t0) (hdt : 0 ≤ dt) :
    |((t0 + dt) / 2 * Real.log ((t0 + dt) / 2)) -
      (t0 / 2 * Real.log (t0 / 2) + (1 / 2 * Real.log (t0 / 2) + 1 / 2) * dt +
        1 / (4 * t0) * dt ^ 2)| ≤
      dt ^ 3 / (12 * t0 ^ 2) := by
  have h := taylor2_nonneg_on
    (f0 := fun t => t / 2 * Real.log (t / 2))
    (f1 := fun t => 1 / 2 * Real.log (t / 2) + 1 / 2)
    (f2 := fun t => 1 / (2 * t))
    (f3 := fun t => -(1 / (2 * t ^ 2)))
    (M := 1 / (2 * t0 ^ 2)) (x0 := t0) (d := dt)
    (fun x hx => by
      have hx0 : 0 < x := lt_of_lt_of_le ht0 hx
      have h1 : HasDerivAt (fun t => t / 2) (1 / 2) x := by simpa using (hasDerivAt_id x).div_const 2
      have h2 : HasDerivAt (fun t => Real.log (t / 2)) ((1 / 2) / (x / 2)) x :=
        h1.log (by positivity)
      exact (h1.mul h2).congr_deriv (by
        have hmul : x / 2 * (1 / 2 / (x / 2)) = 1 / 2 := by field_simp [hx0.ne']
        linarith))
    (fun x hx => by
      have hx0 : 0 < x := lt_of_lt_of_le ht0 hx
      have h1 : HasDerivAt (fun t => t / 2) (1 / 2) x := by simpa using (hasDerivAt_id x).div_const 2
      have h2 := (h1.log (by positivity)).const_mul (1 / 2) |>.add_const (1 / 2)
      exact h2.congr_deriv (by field_simp [hx0.ne']))
    (fun x hx => by
      have hx0 : 0 < x := lt_of_lt_of_le ht0 hx
      have h1 : HasDerivAt (fun t => 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
      exact ((hasDerivAt_const x (1 : ℝ)).div h1 (by positivity)).congr_deriv (by
        field_simp [hx0.ne']; ring))
    (fun x hx => by
      have hx0 : 0 < x := lt_of_lt_of_le ht0 hx
      rw [abs_neg, abs_of_pos (by positivity : 0 < 1 / (2 * x ^ 2))]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith))
    hdt
  convert h using 1
  · congr 1; ring
  · ring

private lemma sqrt_div2pi_taylor2 {t0 dt : ℝ} (ht0 : 0 < t0) (hdt : 0 ≤ dt) :
    let u0 := Real.sqrt (t0 / (2 * Real.pi))
    |Real.sqrt ((t0 + dt) / (2 * Real.pi)) -
      (u0 + (1 / (4 * Real.pi * u0)) * dt - (1 / (32 * Real.pi ^ 2 * u0 ^ 3)) * dt ^ 2)| ≤
      dt ^ 3 / (128 * Real.pi ^ 3 * u0 ^ 5) := by
  intro u0
  have hpi : 0 < Real.pi := Real.pi_pos
  have hu0 : 0 < u0 := Real.sqrt_pos.mpr (by positivity)
  have huSq : ∀ x : ℝ, 0 < x → Real.sqrt (x / (2 * Real.pi)) ^ 2 = x / (2 * Real.pi) :=
    fun x hx => Real.sq_sqrt (by positivity)
  have h := taylor2_nonneg_on
    (f0 := fun t => Real.sqrt (t / (2 * Real.pi)))
    (f1 := fun t => 1 / (4 * Real.pi * Real.sqrt (t / (2 * Real.pi))))
    (f2 := fun t => -(1 / (16 * Real.pi ^ 2 * Real.sqrt (t / (2 * Real.pi)) ^ 3)))
    (f3 := fun t => 3 / (64 * Real.pi ^ 3 * Real.sqrt (t / (2 * Real.pi)) ^ 5))
    (M := 3 / (64 * Real.pi ^ 3 * u0 ^ 5)) (x0 := t0) (d := dt)
    (fun x hx => by
      have hx0 : 0 < x := lt_of_lt_of_le ht0 hx
      have h1 : HasDerivAt (fun t => t / (2 * Real.pi)) (1 / (2 * Real.pi)) x := by
        simpa using (hasDerivAt_id x).div_const (2 * Real.pi)
      have hux : Real.sqrt (x / (2 * Real.pi)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      exact (h1.sqrt (by positivity)).congr_deriv (by field_simp [hpi.ne', hux]; ring))
    (fun x hx => by
      have hx0 : 0 < x := lt_of_lt_of_le ht0 hx
      have hux : 0 < Real.sqrt (x / (2 * Real.pi)) := Real.sqrt_pos.mpr (by positivity)
      have h1 : HasDerivAt (fun t => t / (2 * Real.pi)) (1 / (2 * Real.pi)) x := by
        simpa using (hasDerivAt_id x).div_const (2 * Real.pi)
      exact ((hasDerivAt_const x (1 : ℝ)).div
        ((h1.sqrt (by positivity)).const_mul (4 * Real.pi)) (by positivity)).congr_deriv
        (by field_simp [hpi.ne', hux.ne']; ring))
    (fun x hx => by
      have hx0 : 0 < x := lt_of_lt_of_le ht0 hx
      have hux : 0 < Real.sqrt (x / (2 * Real.pi)) := Real.sqrt_pos.mpr (by positivity)
      have h1 : HasDerivAt (fun t => t / (2 * Real.pi)) (1 / (2 * Real.pi)) x := by
        simpa using (hasDerivAt_id x).div_const (2 * Real.pi)
      have hs := h1.sqrt (by positivity)
      have h3 : HasDerivAt (fun t => Real.sqrt (t / (2 * Real.pi)) ^ 3)
          ((1 / (2 * Real.pi) / (2 * Real.sqrt (x / (2 * Real.pi)))) * (Real.sqrt (x / (2 * Real.pi)) * Real.sqrt (x / (2 * Real.pi))) +
           Real.sqrt (x / (2 * Real.pi)) * ((1 / (2 * Real.pi) / (2 * Real.sqrt (x / (2 * Real.pi)))) * Real.sqrt (x / (2 * Real.pi)) +
             Real.sqrt (x / (2 * Real.pi)) * (1 / (2 * Real.pi) / (2 * Real.sqrt (x / (2 * Real.pi)))))) x :=
        (hs.mul (hs.mul hs)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp only [Pi.mul_apply]; ring)
      exact (((hasDerivAt_const x (1 : ℝ)).div
        (h3.const_mul (16 * Real.pi ^ 2)) (by positivity)).neg).congr_deriv
        (by field_simp [hpi.ne', hux.ne']; ring))
    (fun x hx => by
      have hx0 : 0 < x := lt_of_lt_of_le ht0 hx
      have hux : u0 ≤ Real.sqrt (x / (2 * Real.pi)) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hx (by positivity))
      rw [abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hux 5) (by positivity)))
    hdt
  convert h using 1
  · congr 1; ring
  · ring

end WindowAnchor

section WindowAnchorDef

private noncomputable def constTailTab (t : ℝ) : ℝ :=
  1 / 4 * (Real.pi / 2 - Real.arctan (1 / (2 * t))) +
  (t / 2) / (12 * (1 / 16 + t ^ 2 / 4)) -
  (3 * (1 / 16) * (t / 2) - (t / 2) ^ 3) / (360 * (1 / 16 + t ^ 2 / 4) ^ 3)

private lemma thetaApprox_eq_main_sub_constTailTab {t : ℝ} (ht : 0 < t) :
    riemannSiegelThetaApproximant 2 0 t =
      t / 4 * Real.log (1 / 16 + t ^ 2 / 4) - t / 2 * (1 + Real.log Real.pi) - constTailTab t := by
  rw [BSN.riemannSiegelThetaApproximant_two_zero ht]; unfold constTailTab; ring

private lemma arctan_sub_le_tab (a b : ℝ) : |Real.arctan a - Real.arctan b| ≤ |a - b| := by
  have hd : ∀ x : ℝ, HasDerivAt Real.arctan (1 / (1 + x ^ 2)) x := Real.hasDerivAt_arctan
  have hbd : ∀ x : ℝ, ‖(1 : ℝ) / (1 + x ^ 2)‖ ≤ (1 : ℝ) := fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (1 + x ^ 2)), div_le_one (by positivity)]
    nlinarith [sq_nonneg x]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => hbd x) convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using h

private lemma constTailTab_lip {t0 t Δ : ℝ} (ht0 : 100 ≤ t0) (ht : t0 ≤ t) (hΔ1 : 1 ≤ Δ) (hd : t - t0 ≤ Δ) :
    |constTailTab t - constTailTab t0| ≤ 2 * Δ / t0 ^ 2 := by
  have ht0Pos : 0 < t0 := by linarith
  have htPos : 0 < t := by linarith
  have h1 : |1 / 4 * (Real.pi / 2 - Real.arctan (1 / (2 * t))) -
      1 / 4 * (Real.pi / 2 - Real.arctan (1 / (2 * t0)))| ≤ (1 / 8) * Δ / t0 ^ 2 := by
    have heq : 1 / 4 * (Real.pi / 2 - Real.arctan (1 / (2 * t))) -
        1 / 4 * (Real.pi / 2 - Real.arctan (1 / (2 * t0))) =
        -(1 / 4) * (Real.arctan (1 / (2 * t)) - Real.arctan (1 / (2 * t0))) := by ring
    rw [heq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have ha := arctan_sub_le_tab (1 / (2 * t)) (1 / (2 * t0))
    have hdiff : 1 / (2 * t) - 1 / (2 * t0) = -(t - t0) / (2 * t * t0) := by
      field_simp [htPos.ne', ht0Pos.ne']; ring
    rw [hdiff, abs_div, abs_neg, abs_of_nonneg (sub_nonneg.mpr ht),
      abs_of_pos (show 0 < 2 * t * t0 by positivity)] at ha
    have hden : 2 * t0 ^ 2 ≤ 2 * t * t0 := by nlinarith
    have hbd : (t - t0) / (2 * t * t0) ≤ Δ / (2 * t0 ^ 2) :=
      (div_le_div_of_nonneg_right hd (by positivity)).trans (div_le_div_of_nonneg_left (by linarith) (by positivity) hden)
    have halg : (1 / 4 : ℝ) * (Δ / (2 * t0 ^ 2)) = (1 / 8) * Δ / t0 ^ 2 := by ring
    linarith
  have h2 : |(t / 2) / (12 * (1 / 16 + t ^ 2 / 4)) - (t0 / 2) / (12 * (1 / 16 + t0 ^ 2 / 4))| ≤
      (1 / 6) * Δ / t0 ^ 2 := by
    have hu1 : 0 < 1 + 4 * t ^ 2 := by positivity
    have hu2 : 0 < 1 + 4 * t0 ^ 2 := by positivity
    have hrew : (t / 2) / (12 * (1 / 16 + t ^ 2 / 4)) - (t0 / 2) / (12 * (1 / 16 + t0 ^ 2 / 4)) =
        (2 / 3) * (t - t0) * (1 - 4 * t * t0) / ((1 + 4 * t ^ 2) * (1 + 4 * t0 ^ 2)) := by
      have h16t : 12 * (1 / 16 + t ^ 2 / 4) = 3 / 4 * (1 + 4 * t ^ 2) := by ring
      have h16c : 12 * (1 / 16 + t0 ^ 2 / 4) = 3 / 4 * (1 + 4 * t0 ^ 2) := by ring
      rw [h16t, h16c]; field_simp [hu1.ne', hu2.ne']; ring
    rw [hrew, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3),
      abs_of_nonneg (sub_nonneg.mpr ht), abs_of_pos (mul_pos hu1 hu2)]
    have hnum : |1 - 4 * t * t0| ≤ 4 * t * t0 := by
      rw [abs_of_neg (by nlinarith)]; nlinarith
    have hden : 16 * t ^ 2 * t0 ^ 2 ≤ (1 + 4 * t ^ 2) * (1 + 4 * t0 ^ 2) := by nlinarith [sq_nonneg t, sq_nonneg t0]
    have hnumLe : (2 / 3) * (t - t0) * |1 - 4 * t * t0| ≤ (2 / 3) * Δ * (4 * t * t0) :=
      mul_le_mul (by linarith) hnum (abs_nonneg _) (by linarith)
    calc _ ≤ ((2 / 3) * Δ * (4 * t * t0)) / (16 * t ^ 2 * t0 ^ 2) :=
          div_le_div₀ (by positivity) hnumLe (by positivity) hden
      _ = (1 / 6) * Δ / (t * t0) := by field_simp [htPos.ne', ht0Pos.ne']; ring
      _ ≤ (1 / 6) * Δ / t0 ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have hf3 : ∀ s : ℝ, t0 ≤ s →
      |(3 * (1 / 16) * (s / 2) - (s / 2) ^ 3) / (360 * (1 / 16 + s ^ 2 / 4) ^ 3)| ≤ (1 / 2000) * Δ / t0 ^ 2 := by
    intro s hs
    have hsPos : 0 < s := by linarith
    have hsGe : 100 ≤ s := by linarith
    rw [abs_div, abs_of_pos (show 0 < 360 * (1 / 16 + s ^ 2 / 4) ^ 3 by positivity)]
    have hnum : |3 * (1 / 16) * (s / 2) - (s / 2) ^ 3| ≤ s ^ 3 / 8 := by
      rw [abs_of_nonpos (by nlinarith [sq_nonneg s])]; nlinarith
    have hden : 360 * (s ^ 2 / 4) ^ 3 ≤ 360 * (1 / 16 + s ^ 2 / 4) ^ 3 := by gcongr; linarith
    calc _ ≤ (s ^ 3 / 8) / (360 * (s ^ 2 / 4) ^ 3) := div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 1 / (45 * s ^ 3) := by field_simp [hsPos.ne']; ring
      _ ≤ 1 / (45 * (100 * t0 ^ 2)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [sq_nonneg t0, show s ^ 3 = s * s ^ 2 by ring])
      _ ≤ (1 / 2000) * Δ / t0 ^ 2 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg t0]
  have h3 : |(3 * (1 / 16) * (t / 2) - (t / 2) ^ 3) / (360 * (1 / 16 + t ^ 2 / 4) ^ 3) -
      (3 * (1 / 16) * (t0 / 2) - (t0 / 2) ^ 3) / (360 * (1 / 16 + t0 ^ 2 / 4) ^ 3)| ≤ (1 / 1000) * Δ / t0 ^ 2 := by
    have hsum : (1 / 2000 : ℝ) * Δ / t0 ^ 2 + (1 / 2000) * Δ / t0 ^ 2 = (1 / 1000) * Δ / t0 ^ 2 := by ring
    have := (abs_sub _ _).trans (add_le_add (hf3 t ht) (hf3 t0 le_rfl)); linarith
  have hsp : constTailTab t - constTailTab t0 =
      (1 / 4 * (Real.pi / 2 - Real.arctan (1 / (2 * t))) - 1 / 4 * (Real.pi / 2 - Real.arctan (1 / (2 * t0)))) +
      ((t / 2) / (12 * (1 / 16 + t ^ 2 / 4)) - (t0 / 2) / (12 * (1 / 16 + t0 ^ 2 / 4))) -
      ((3 * (1 / 16) * (t / 2) - (t / 2) ^ 3) / (360 * (1 / 16 + t ^ 2 / 4) ^ 3) -
       (3 * (1 / 16) * (t0 / 2) - (t0 / 2) ^ 3) / (360 * (1 / 16 + t0 ^ 2 / 4) ^ 3)) := by
    unfold constTailTab; ring
  rw [hsp]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have hpos : 0 < Δ / t0 ^ 2 := by positivity
  have hcomb : (1 / 8 : ℝ) * Δ / t0 ^ 2 + (1 / 6) * Δ / t0 ^ 2 + (1 / 1000) * Δ / t0 ^ 2 ≤ 2 * Δ / t0 ^ 2 := by
    have ha : (1 / 8 : ℝ) * Δ / t0 ^ 2 + (1 / 6) * Δ / t0 ^ 2 + (1 / 1000) * Δ / t0 ^ 2 = (1756 / 6000 : ℝ) * (Δ / t0 ^ 2) := by ring
    have hb : 2 * Δ / t0 ^ 2 = 2 * (Δ / t0 ^ 2) := by ring
    linarith
  linarith

/-- Window-amortized pure-`Nat` anchor verified ONCE per window in `F128`, eliminating ALL
    per-zero `thetaApprox128`, `computeRSGeom`, `correction128`, and `checkNyq128` calls! -/
structure SincWindowAnchor where
  ν : Nat
  t0Num : Nat
  hNum : Nat
  tShift : Nat
  den : Nat
  pLoWin : Nat
  pHiWin : Nat
  epsGrid48 : Nat
  tNegQuarter48 : Nat
  tNegQuarterErr48 : Nat
  errRS0_48 : Nat
  phi0T96 : Nat
  phi1T96 : Nat
  phi2T128 : Nat
  phiErr48 : Nat
  p0_96 : Nat
  p1_96 : Nat
  p2_128 : Nat
  lipSlope48 : Nat
  deriving Inhabited

/-- Pure-`Nat` turns96 evaluation of `sincTargetPhase wa.ν (pNum / wa.den) / (2π) mod 1`
    at offset `dp = pNum - wa.pLoWin ≥ 0` (2 integer multiplies, `< 0.02 ms`!). -/
@[inline] def evalTurns96 (wa : SincWindowAnchor) (dp : Nat) : Nat :=
  let t1 := Nat.div (Nat.mul wa.phi1T96 dp) wa.den
  let t2 := Nat.div (Nat.shiftRight (Nat.mul (Nat.mul wa.phi2T128 dp) dp) 32) (Nat.mul wa.den wa.den)
  Nat.land (Nat.add (Nat.add wa.phi0T96 t1) t2) MASK96

/-- Pure-`Nat` Q96 evaluation of `p(t) = √(t / (2π)) - ν` at offset `dp = pNum - wa.pLoWin ≥ 0`. -/
@[inline] def evalP96 (wa : SincWindowAnchor) (dp : Nat) : Nat :=
  let l1 := Nat.div (Nat.mul wa.p1_96 dp) wa.den
  let q2 := Nat.div (Nat.shiftRight (Nat.mul (Nat.mul wa.p2_128 dp) dp) 32) (Nat.mul wa.den wa.den)
  Nat.sub (Nat.add wa.p0_96 l1) q2

@[inline] def opt1Bind {α : Type} (o : Option α) (f : α → Bool) : Bool :=
  match o with
  | some a => f a
  | none => false

@[inline] def opt2Bind {α β : Type} (o1 : Option α) (o2 : Option β) (f : α → β → Bool) : Bool :=
  match o1, o2 with
  | some a, some b => f a b
  | _, _ => false

@[inline] def opt3Bind {α β γ : Type} (o1 : Option α) (o2 : Option β) (o3 : Option γ)
    (f : α → β → γ → Bool) : Bool :=
  match o1, o2, o3 with
  | some a, some b, some c => f a b c
  | _, _, _ => false

/-- Pure-`Nat` `F128` verifier for `SincWindowAnchor` — runs ONCE per window (`~0.1 s`)! -/
def checkSincWindowAnchor (a : ThetaAnchor) (logNu : F128) (wa : SincWindowAnchor) : Bool :=
  (Nat.ble 1 wa.ν && Nat.ble wa.ν 70805 &&
   Nat.ble 1 wa.hNum && Nat.ble 1 wa.den && Nat.ble wa.tShift 80 &&
   Nat.ble wa.pLoWin wa.pHiWin &&
   Nat.ble (Nat.mul 100 wa.den) wa.pLoWin &&
   Nat.ble (Nat.sub wa.pHiWin wa.pLoWin) (Nat.mul 2048 wa.den) &&
   Nat.blt wa.phi0T96 (1 <<< 96) &&
   Nat.ble wa.tNegQuarter48 Q48 &&
   checkNyq128 logNu wa.hNum wa.tShift) &&
  opt3Bind (computeRSGeom (F128.ofRat false wa.pLoWin wa.den))
           (computeRSGeom (F128.ofRat false wa.pHiWin wa.den))
           (thetaApprox128 a (F128.ofRat false wa.pLoWin wa.den))
    fun gLo gHi θLo =>
      let tLoF := F128.ofRat false wa.pLoWin wa.den
      let tnq128 : Int := (Nat.shiftLeft wa.tNegQuarter48 80 : Int)
      let tnqErrLo := (tnq128 - gLo.tNegQuarter.c).natAbs + gLo.tNegQuarter.r
      let tnqErrHi := (tnq128 - gHi.tNegQuarter.c).natAbs + gHi.tNegQuarter.r
      let tnqLim := Nat.shiftLeft wa.tNegQuarterErr48 80
      (gLo.ν == wa.ν && gHi.ν == wa.ν &&
       Nat.ble gLo.errBound (Nat.shiftLeft wa.errRS0_48 80) &&
       Nat.ble tnqErrLo tnqLim && Nat.ble tnqErrHi tnqLim) &&
      let invNu := (F128.ofInt 1).divNat wa.ν
      let pOverNu := gLo.p.mul invNu
      let uLoF := (F128.ofInt wa.ν).add gLo.p
      opt2Bind (log1p128 16 12 pOverNu) uLoF.invPos fun l1p invULo =>
        let invTLo := (F128.ofInt wa.den).divNat wa.pLoWin
        let φ0TurnsF := (θLo.sub ((logNu.divPow2 1).mul tLoF)).mul invTwoPiF
        let φ1TurnsF := ((logNu.divPow2 1).add l1p).mul invTwoPiF
        let φ2TurnsF := (invTwoPiF.mul invTLo).divPow2 2
        let k0 : Int := (φ0TurnsF.c - (Nat.shiftLeft wa.phi0T96 32 : Int) + (Q / 2 : Int)) / (Q : Int)
        let φ0Diff := ((φ0TurnsF.c - k0 * (Q : Int)) - (Nat.shiftLeft wa.phi0T96 32 : Int)).natAbs + φ0TurnsF.r
        let φ1Diff := (φ1TurnsF.c - (Nat.shiftLeft wa.phi1T96 32 : Int)).natAbs + φ1TurnsF.r
        let φ2Diff := (φ2TurnsF.c - (wa.phi2T128 : Int)).natAbs + φ2TurnsF.r
        let deltaInt := Nat.max 1 (Nat.div (Nat.add (Nat.sub wa.pHiWin wa.pLoWin) (wa.den - 1)) wa.den)
        let tLoInt := Nat.div wa.pLoWin wa.den
        let turnsErr128 := φ0Diff + deltaInt * φ1Diff + deltaInt * deltaInt * φ2Diff + (3 <<< 32)
        let radErr128 := 7 * turnsErr128
        let tailErr128 :=
          (Q / (6 * tLoInt * tLoInt * tLoInt) + 1) +
          (2 * deltaInt * Q / (tLoInt * tLoInt) + 1) +
          (Q / (8 * tLoInt) + 1) +
          (deltaInt * deltaInt * deltaInt * Q / (12 * tLoInt * tLoInt) + 1)
        let p1F := (invTwoPiF.mul invULo).divPow2 1
        let invU3 := (invULo.mul invULo).mul invULo
        let p2F := ((invTwoPiF.mul invTwoPiF).mul invU3).divPow2 3
        let p0Diff := (gLo.p.c - (Nat.shiftLeft wa.p0_96 32 : Int)).natAbs + gLo.p.r
        let p1Diff := (p1F.c - (Nat.shiftLeft wa.p1_96 32 : Int)).natAbs + p1F.r
        let p2Diff := (p2F.c - (wa.p2_128 : Int)).natAbs + p2F.r
        let nu5 := wa.ν * wa.ν * wa.ν * wa.ν * wa.ν
        let pTayErr128 := deltaInt * deltaInt * deltaInt * Q / (3600 * nu5) + 1
        let pTotErr128 := p0Diff + deltaInt * p1Diff + deltaInt * deltaInt * p2Diff + (3 <<< 32) + pTayErr128
        let pMonoOk := Nat.ble (deltaInt * wa.p2_128) (Nat.shiftLeft wa.p1_96 32)
        let sqrtNuHi := Nat.sqrt wa.ν + 1
        let lipF := (logNu.smul sqrtNuHi).divNat wa.den
        let lipOk := Nat.ble lipF.absBound (Nat.shiftLeft wa.lipSlope48 80)
        Nat.ble (radErr128 + tailErr128) (Nat.shiftLeft wa.phiErr48 80) &&
          Nat.ble pTotErr128 (1 <<< 80) && pMonoOk && lipOk

end WindowAnchorDef

section WindowAnchorSound

/-- Semantic validity of a window-amortized `SincWindowAnchor` across `[pLoWin/den, pHiWin/den]`. -/
structure SincWindowAnchor.Valid (wa : SincWindowAnchor) : Prop where
  hν1 : 1 ≤ wa.ν
  hνMax : wa.ν ≤ 70805
  hh1 : 1 ≤ wa.hNum
  hdenPos : 0 < wa.den
  htShift : wa.tShift ≤ 80
  hWinOrd : wa.pLoWin ≤ wa.pHiWin
  hNyq : (Real.log (wa.ν : ℝ) / 2) * ((wa.hNum : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)) / (2 * Real.pi) + 45 / 100 ≤ 1 / 2
  hT16 : ∀ t : ℝ, (wa.pLoWin : ℝ) / (wa.den : ℝ) ≤ t → t ≤ (wa.pHiWin : ℝ) / (wa.den : ℝ) → 16 ≤ t / (2 * Real.pi)
  hFloor : ∀ t : ℝ, (wa.pLoWin : ℝ) / (wa.den : ℝ) ≤ t → t ≤ (wa.pHiWin : ℝ) / (wa.den : ℝ) →
    Nat.floor (Real.sqrt (t / (2 * Real.pi))) = wa.ν
  hErrRS0 : ∀ t : ℝ, (wa.pLoWin : ℝ) / (wa.den : ℝ) ≤ t → t ≤ (wa.pHiWin : ℝ) / (wa.den : ℝ) →
    hardyZErrorBoundRS₀ t ≤ (wa.errRS0_48 : ℝ) / Q48R
  hTnqLe : wa.tNegQuarter48 ≤ Q48
  hTnq : ∀ t : ℝ, (wa.pLoWin : ℝ) / (wa.den : ℝ) ≤ t → t ≤ (wa.pHiWin : ℝ) / (wa.den : ℝ) →
    |(wa.tNegQuarter48 : ℝ) / Q48R - (t / (2 * Real.pi)) ^ (-(1 / 4 : ℝ))| ≤ (wa.tNegQuarterErr48 : ℝ) / Q48R
  hRot : ∀ pNum : Nat, wa.pLoWin ≤ pNum → pNum ≤ wa.pHiWin →
    ‖cn48Val (cosSinTurns48 (evalTurns96 wa (Nat.sub pNum wa.pLoWin))) -
      expI (sincTargetPhase wa.ν ((pNum : ℝ) / (wa.den : ℝ)))‖ ≤
      ((wa.phiErr48 + 137 : Nat) : ℝ) / Q48R
  hP96 : ∀ pNum : Nat, wa.pLoWin ≤ pNum → pNum ≤ wa.pHiWin →
    |((evalP96 wa (Nat.sub pNum wa.pLoWin) : Nat) : ℝ) / Q96R -
      (Real.sqrt (((pNum : ℝ) / (wa.den : ℝ)) / (2 * Real.pi)) - (wa.ν : ℝ))| ≤ 1 / Q48R
  hLip : Real.sqrt (wa.ν : ℝ) * Real.log (wa.ν : ℝ) / (wa.den : ℝ) ≤ (wa.lipSlope48 : ℝ) / Q48R

private theorem opt1Bind_true {α : Type} {o : Option α} {f : α → Bool}
    (h : opt1Bind o f = true) :
    ∃ a, o = some a ∧ f a = true := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

private theorem opt2Bind_true {α β : Type} {o1 : Option α} {o2 : Option β} {f : α → β → Bool}
    (h : opt2Bind o1 o2 f = true) :
    ∃ a b, o1 = some a ∧ o2 = some b ∧ f a b = true := by
  cases o1 with
  | none => cases h
  | some a =>
    cases o2 with
    | none => cases h
    | some b => exact ⟨a, b, rfl, rfl, h⟩

private theorem opt3Bind_true {α β γ : Type} {o1 : Option α} {o2 : Option β} {o3 : Option γ}
    {f : α → β → γ → Bool} (h : opt3Bind o1 o2 o3 f = true) :
    ∃ a b c, o1 = some a ∧ o2 = some b ∧ o3 = some c ∧ f a b c = true := by
  cases o1 with
  | none => cases h
  | some a =>
    cases o2 with
    | none => cases h
    | some b =>
      cases o3 with
      | none => cases h
      | some c => exact ⟨a, b, c, rfl, rfl, rfl, h⟩

private lemma checkNyq128_sound_tab {logNu : F128} {ν hNum tShift : Nat}
    (hlogNu : logNu.Encloses (Real.log (ν : ℝ)))
    (hok : checkNyq128 logNu hNum tShift = true) :
    (Real.log (ν : ℝ) / 2) * ((hNum : ℝ) / ((2 ^ tShift : Nat) : ℝ)) / (2 * Real.pi) + 45 / 100 ≤ 1 / 2 := by
  unfold checkNyq128 at hok; dsimp only at hok
  set nyqF := ((logNu.divPow2 1).mul (F128.ofRat false hNum (1 <<< tShift))).mul invTwoPiF
  have hhFE : (F128.ofRat false hNum (1 <<< tShift)).Encloses ((hNum : ℝ) / ((2 ^ tShift : Nat) : ℝ)) := by
    have h1 : 1 <<< tShift = 2 ^ tShift := by rw [Nat.shiftLeft_eq, one_mul]
    rw [h1]; simpa [sfrac_false_div] using F128.ofRat_encloses (Nat.pow_pos (by decide : 0 < 2)) false (a := hNum)
  have hnyqE : nyqF.Encloses ((Real.log (ν : ℝ) / 2) * ((hNum : ℝ) / ((2 ^ tShift : Nat) : ℝ)) / (2 * Real.pi)) := by
    have h1 := F128.mul_encloses (F128.mul_encloses (F128.divPow2_encloses 1 hlogNu) hhFE) invTwoPiF_encloses
    convert h1 using 1; norm_num; ring
  have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
  have hup := (abs_le.mp hnyqE).2
  have hleR : ((nyqF.c : ℝ) + (nyqF.r : ℝ)) / (Q : Nat) ≤ 1 / 20 := by
    rw [div_le_iff₀ hQR]
    cases hv : nyqF.c + (nyqF.r : Int) with
    | ofNat n =>
      rw [hv] at hok
      have hn : n * 20 ≤ Q := Nat.le_of_ble_eq_true hok
      have hcast : (nyqF.c : ℝ) + (nyqF.r : ℝ) = (n : ℝ) := by
        have : ((nyqF.c + (nyqF.r : Int) : Int) : ℝ) = ((Int.ofNat n : Int) : ℝ) := congrArg Int.cast hv
        simpa using this
      rw [hcast]
      have hnR : (n : ℝ) * 20 ≤ ((Q : Nat) : ℝ) := by
        have := Nat.cast_le (α := ℝ).mpr hn
        rwa [Nat.cast_mul, Nat.cast_ofNat] at this
      rw [show (1 / 20 : ℝ) * ((Q : Nat) : ℝ) = ((Q : Nat) : ℝ) / 20 by ring,
        le_div_iff₀ (by norm_num : (0 : ℝ) < 20)]
      exact hnR
    | negSucc a =>
      have hcast : (nyqF.c : ℝ) + (nyqF.r : ℝ) = -((a : ℝ) + 1) := by
        have : ((nyqF.c + (nyqF.r : Int) : Int) : ℝ) = ((Int.negSucc a : Int) : ℝ) := congrArg Int.cast hv
        simpa [Int.cast_negSucc] using this
      rw [hcast]; linarith
  linarith

private lemma f128_center_diff_bound {f : F128} {x y : ℝ} {n : Int}
    (hf : f.Encloses x) (hy : y = (n : ℝ) / (Q : Nat)) :
    |x - y| ≤ (((f.c - n).natAbs + f.r : Nat) : ℝ) / (Q : Nat) := by
  have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
  have h1 : |(f.c : ℝ) / (Q : Nat) - y| = (((f.c - n).natAbs : Nat) : ℝ) / (Q : Nat) := by
    rw [hy, ← sub_div, abs_div, abs_of_pos hQR, ← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have htri := abs_sub_le x ((f.c : ℝ) / (Q : Nat)) y
  rw [Nat.cast_add, add_div]
  unfold F128.Encloses at hf
  linarith

private lemma expI_sub_norm_le_abs (a b : ℝ) : ‖expI a - expI b‖ ≤ |a - b| := by
  have hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => Complex.exp (I * (x : ℂ)))
      (I * Complex.exp (I * (t : ℂ))) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => I * (x : ℂ)) I t := by simpa using h1.const_mul I
    simpa [mul_comm] using h2.cexp
  have hbd : ∀ t : ℝ, ‖I * Complex.exp (I * (t : ℂ))‖ ≤ (1 : ℝ) := fun t => by
    rw [norm_mul, Complex.norm_I, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ => Complex.exp (I * (x : ℂ))) (s := Set.univ) (C := (1 : ℝ))
    (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hbd t) convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa [expI, Real.norm_eq_abs] using h

private lemma expI_add_int_mul_twoPi (θ : ℝ) (k : ℤ) :
    expI (θ + (k : ℝ) * (2 * Real.pi)) = expI θ := by
  unfold expI
  rw [show I * ((θ + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
      I * (θ : ℂ) + (k : ℂ) * (2 * Real.pi * I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end WindowAnchorSound

section WindowAnchorProof

private lemma nat_div_real_sub_le (a b : Nat) (hb : 0 < b) :
    |((Nat.div a b : Nat) : ℝ) - (a : ℝ) / (b : ℝ)| ≤ 1 := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have h1 : (Nat.div a b) * b ≤ a := Nat.div_mul_le_self a b
  have h2 : a < (Nat.div a b + 1) * b := by
    have := Nat.lt_div_mul_add (a := a) hb; rw [Nat.add_mul, Nat.one_mul]; exact this
  have h1R : ((Nat.div a b : Nat) : ℝ) * (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast h1
  have h2R : (a : ℝ) < (((Nat.div a b : Nat) : ℝ) + 1) * (b : ℝ) := by exact_mod_cast h2
  rw [abs_le]
  constructor
  · have : (a : ℝ) / (b : ℝ) < ((Nat.div a b : Nat) : ℝ) + 1 := (div_lt_iff₀ hbR).mpr h2R
    linarith
  · have : ((Nat.div a b : Nat) : ℝ) ≤ (a : ℝ) / (b : ℝ) := (le_div_iff₀ hbR).mpr h1R
    linarith

private lemma nat_ceil_div_ge (a b : Nat) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((Nat.max 1 (Nat.div (Nat.add a (b - 1)) b) : Nat) : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have h1 : a ≤ (a + (b - 1)) / b * b := by
    have := Nat.lt_mul_div_succ (a + (b - 1)) hb
    rw [Nat.mul_succ, mul_comm b] at this; omega
  have h2 : (a + (b - 1)) / b ≤ max 1 ((a + (b - 1)) / b) := Nat.le_max_right _ _
  have h3 : a ≤ max 1 ((a + (b - 1)) / b) * b := le_trans h1 (Nat.mul_le_mul_right b h2)
  rw [div_le_iff₀ hbR]; exact_mod_cast h3

private lemma nat_div_Q_bound {num den : Nat} (hden : 0 < den) :
    (num : ℝ) / (den : ℝ) ≤ (((num * Q / den + 1 : Nat) : ℝ)) / (Q : Nat) := by
  have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hlt : num * Q < (num * Q / den + 1) * den := by
    have := Nat.lt_div_mul_add (a := num * Q) hden; rw [Nat.add_mul, Nat.one_mul]; exact this
  have hleR : (num : ℝ) * (Q : Nat) ≤ ((num * Q / den + 1 : Nat) : ℝ) * (den : ℝ) := by
    exact_mod_cast hlt.le
  rw [div_le_div_iff₀ hdenR hQR]; linarith

private theorem Q_eq_Q48_mul_pow80_tab : ((Q : Nat) : ℝ) = Q48R * ((2 ^ 80 : Nat) : ℝ) := by
  have hQ : ((Q : Nat) : ℝ) = (2 : ℝ) ^ (128 : Nat) := by
    unfold Q BITS; rw [Nat.cast_pow, Nat.cast_ofNat]
  have h48N : Q48 = 2 ^ 48 := by unfold Q48; decide
  have h48 : Q48R = (2 : ℝ) ^ (48 : Nat) := by
    rw [show Q48R = (Q48 : ℝ) from rfl, h48N, Nat.cast_pow, Nat.cast_ofNat]
  rw [hQ, h48, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]

private theorem Q_eq_Q96_mul_pow32_tab : ((Q : Nat) : ℝ) = Q96R * ((2 ^ 32 : Nat) : ℝ) := by
  have hQ : ((Q : Nat) : ℝ) = (2 : ℝ) ^ (128 : Nat) := by
    unfold Q BITS; rw [Nat.cast_pow, Nat.cast_ofNat]
  have h96 : Q96R = (2 : ℝ) ^ (96 : Nat) := by
    unfold Q96R; rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [hQ, h96, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]

private theorem pow80_ne_zero_tab : ((2 ^ 80 : Nat) : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.pow_pos (by decide : 0 < 2)).ne'

private theorem pow32_ne_zero_tab : ((2 ^ 32 : Nat) : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.pow_pos (by decide : 0 < 2)).ne'

private lemma anchor_hTnq {wa : SincWindowAnchor} {fLo fHi : F128}
    (hdenPos : 0 < wa.den) (hpLoPos : 0 < wa.pLoWin)
    (hfLo : fLo.Encloses (((wa.pLoWin : ℝ) / (wa.den : ℝ) / (2 * Real.pi)) ^ (-(1 / 4 : ℝ))))
    (hfHi : fHi.Encloses (((wa.pHiWin : ℝ) / (wa.den : ℝ) / (2 * Real.pi)) ^ (-(1 / 4 : ℝ))))
    (hLoB : (((Nat.shiftLeft wa.tNegQuarter48 80 : Int) - fLo.c).natAbs + fLo.r) ≤ Nat.shiftLeft wa.tNegQuarterErr48 80)
    (hHiB : (((Nat.shiftLeft wa.tNegQuarter48 80 : Int) - fHi.c).natAbs + fHi.r) ≤ Nat.shiftLeft wa.tNegQuarterErr48 80) :
    ∀ t : ℝ, (wa.pLoWin : ℝ) / (wa.den : ℝ) ≤ t → t ≤ (wa.pHiWin : ℝ) / (wa.den : ℝ) →
      |(wa.tNegQuarter48 : ℝ) / Q48R - (t / (2 * Real.pi)) ^ (-(1 / 4 : ℝ))| ≤ (wa.tNegQuarterErr48 : ℝ) / Q48R := by
  intro t h1 h2
  have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
  have hdenR : (0 : ℝ) < (wa.den : ℝ) := Nat.cast_pos.mpr hdenPos
  have htLoPos : 0 < (wa.pLoWin : ℝ) / (wa.den : ℝ) := by positivity
  have htPos : 0 < t := lt_of_lt_of_le htLoPos h1
  have hqVal : (wa.tNegQuarter48 : ℝ) / Q48R = (((Nat.shiftLeft wa.tNegQuarter48 80 : Int) : ℝ)) / (Q : Nat) := by
    rw [Int.cast_natCast, nat_shiftLeft_mul, Nat.cast_mul, Q_eq_Q48_mul_pow80_tab, mul_div_mul_right _ _ pow80_ne_zero_tab]
  have herrEq : (wa.tNegQuarterErr48 : ℝ) / Q48R = ((Nat.shiftLeft wa.tNegQuarterErr48 80 : Nat) : ℝ) / (Q : Nat) := by
    rw [nat_shiftLeft_mul, Nat.cast_mul, Q_eq_Q48_mul_pow80_tab, mul_div_mul_right _ _ pow80_ne_zero_tab]
  have hElo : |((wa.pLoWin : ℝ) / (wa.den : ℝ) / (2 * Real.pi)) ^ (-(1 / 4 : ℝ)) - (wa.tNegQuarter48 : ℝ) / Q48R| ≤
      (wa.tNegQuarterErr48 : ℝ) / Q48R := by
    have h := f128_center_diff_bound hfLo hqVal
    have hsw : (fLo.c - (Nat.shiftLeft wa.tNegQuarter48 80 : Int)).natAbs =
        ((Nat.shiftLeft wa.tNegQuarter48 80 : Int) - fLo.c).natAbs := by
      rw [← Int.natAbs_neg]; congr 1; omega
    rw [hsw] at h
    exact h.trans (herrEq.symm ▸ div_le_div_of_nonneg_right (Nat.cast_le.mpr hLoB) hQR.le)
  have hEhi : |((wa.pHiWin : ℝ) / (wa.den : ℝ) / (2 * Real.pi)) ^ (-(1 / 4 : ℝ)) - (wa.tNegQuarter48 : ℝ) / Q48R| ≤
      (wa.tNegQuarterErr48 : ℝ) / Q48R := by
    have h := f128_center_diff_bound hfHi hqVal
    have hsw : (fHi.c - (Nat.shiftLeft wa.tNegQuarter48 80 : Int)).natAbs =
        ((Nat.shiftLeft wa.tNegQuarter48 80 : Int) - fHi.c).natAbs := by
      rw [← Int.natAbs_neg]; congr 1; omega
    rw [hsw] at h
    exact h.trans (herrEq.symm ▸ div_le_div_of_nonneg_right (Nat.cast_le.mpr hHiB) hQR.le)
  have hmono1 : (t / (2 * Real.pi)) ^ (-(1 / 4 : ℝ)) ≤ ((wa.pLoWin : ℝ) / (wa.den : ℝ) / (2 * Real.pi)) ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (div_le_div_of_nonneg_right h1 (by positivity)) (by norm_num)
  have hmono2 : ((wa.pHiWin : ℝ) / (wa.den : ℝ) / (2 * Real.pi)) ^ (-(1 / 4 : ℝ)) ≤ (t / (2 * Real.pi)) ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (div_le_div_of_nonneg_right h2 (by positivity)) (by norm_num)
  rw [abs_le] at hElo hEhi ⊢
  exact ⟨by linarith only [hElo.2, hmono1], by linarith only [hEhi.1, hmono2]⟩

private lemma anchor_hLip {wa : SincWindowAnchor} {logNu : F128}
    (hν1 : 1 ≤ wa.ν) (hdenPos : 0 < wa.den)
    (hlogNu : logNu.Encloses (Real.log (wa.ν : ℝ)))
    (hLipB : ((logNu.smul (Nat.sqrt wa.ν + 1)).divNat wa.den).absBound ≤ Nat.shiftLeft wa.lipSlope48 80) :
    Real.sqrt (wa.ν : ℝ) * Real.log (wa.ν : ℝ) / (wa.den : ℝ) ≤ (wa.lipSlope48 : ℝ) / Q48R := by
  have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
  have hdenR : (0 : ℝ) < (wa.den : ℝ) := Nat.cast_pos.mpr hdenPos
  have hsqLe : Real.sqrt (wa.ν : ℝ) ≤ ((Nat.sqrt wa.ν + 1 : Nat) : ℝ) := by
    rw [Real.sqrt_le_left (Nat.cast_nonneg _)]
    have hsq : wa.ν ≤ (Nat.sqrt wa.ν + 1) * (Nat.sqrt wa.ν + 1) := (Nat.lt_succ_sqrt wa.ν).le
    have hsqR : (wa.ν : ℝ) ≤ ((Nat.sqrt wa.ν + 1 : Nat) : ℝ) * ((Nat.sqrt wa.ν + 1 : Nat) : ℝ) := by
      exact_mod_cast hsq
    rwa [← sq] at hsqR
  have hlogNN : 0 ≤ Real.log (wa.ν : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hν1)
  have hlipE : ((logNu.smul (Nat.sqrt wa.ν + 1)).divNat wa.den).Encloses
      (((Nat.sqrt wa.ν + 1 : Nat) : ℝ) * Real.log (wa.ν : ℝ) / (wa.den : ℝ)) := by
    have h1 := F128.divNat_encloses hdenPos (F128.smul_encloses (Nat.sqrt wa.ν + 1) hlogNu)
    convert h1 using 1; push_cast; ring
  have hbd1 : (((Nat.sqrt wa.ν + 1 : Nat) : ℝ) * Real.log (wa.ν : ℝ) / (wa.den : ℝ)) ≤
      ((((logNu.smul (Nat.sqrt wa.ν + 1)).divNat wa.den).absBound : Nat) : ℝ) / (Q : Nat) :=
    (le_abs_self _).trans (F128.abs_le_absBound hlipE)
  have hbd2 : ((((logNu.smul (Nat.sqrt wa.ν + 1)).divNat wa.den).absBound : Nat) : ℝ) / (Q : Nat) ≤
      (wa.lipSlope48 : ℝ) / Q48R := by
    rw [show (wa.lipSlope48 : ℝ) / Q48R = ((Nat.shiftLeft wa.lipSlope48 80 : Nat) : ℝ) / (Q : Nat) by
      rw [nat_shiftLeft_mul, Nat.cast_mul, Q_eq_Q48_mul_pow80_tab, mul_div_mul_right _ _ pow80_ne_zero_tab]]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hLipB) hQR.le
  have hbd0 : Real.sqrt (wa.ν : ℝ) * Real.log (wa.ν : ℝ) / (wa.den : ℝ) ≤
      ((Nat.sqrt wa.ν + 1 : Nat) : ℝ) * Real.log (wa.ν : ℝ) / (wa.den : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsqLe hlogNN) hdenR.le
  linarith only [hbd0, hbd1, hbd2]

private lemma anchor_div1_err (c dp den : Nat) (hden : 0 < den) :
    |((Nat.div (Nat.mul c dp) den : Nat) : ℝ) / Q96R - (c : ℝ) / Q96R * ((dp : ℝ) / (den : ℝ))| ≤ 1 / Q96R := by
  have h := nat_div_real_sub_le (Nat.mul c dp) den hden
  have hsp : ((Nat.div (Nat.mul c dp) den : Nat) : ℝ) / Q96R - (c : ℝ) / Q96R * ((dp : ℝ) / (den : ℝ)) =
      (((Nat.div (Nat.mul c dp) den : Nat) : ℝ) - ((Nat.mul c dp : Nat) : ℝ) / (den : ℝ)) / Q96R := by
    rw [nat_mul_eq, Nat.cast_mul]; ring
  rw [hsp, abs_div, abs_of_pos Q96R_pos]
  exact div_le_div_of_nonneg_right h Q96R_pos.le

private lemma anchor_div2_err (c dp den : Nat) (hden : 0 < den) :
    |((Nat.div (Nat.shiftRight (Nat.mul (Nat.mul c dp) dp) 32) (Nat.mul den den) : Nat) : ℝ) / Q96R -
      (c : ℝ) / (Q : Nat) * ((dp : ℝ) / (den : ℝ)) ^ 2| ≤ 2 / Q96R := by
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hQ96Q := Q_eq_Q96_mul_pow32_tab
  have h232 := pow32_ne_zero_tab
  have h1 := nat_div_real_sub_le (Nat.shiftRight (Nat.mul (Nat.mul c dp) dp) 32) (Nat.mul den den) (Nat.mul_pos hden hden)
  have h2 := abs_nat_shiftRight_sub_le (Nat.mul (Nat.mul c dp) dp) 32
  have hd2Ge : (1 : ℝ) ≤ ((Nat.mul den den : Nat) : ℝ) := by
    rw [nat_mul_eq, Nat.cast_mul]; exact_mod_cast Nat.mul_pos hden hden
  have hsp : ((Nat.div (Nat.shiftRight (Nat.mul (Nat.mul c dp) dp) 32) (Nat.mul den den) : Nat) : ℝ) -
      ((c : ℝ) / ((2 ^ 32 : Nat) : ℝ) * ((dp : ℝ) / (den : ℝ)) ^ 2) =
      (((Nat.div (Nat.shiftRight (Nat.mul (Nat.mul c dp) dp) 32) (Nat.mul den den) : Nat) : ℝ) -
       ((Nat.shiftRight (Nat.mul (Nat.mul c dp) dp) 32 : Nat) : ℝ) / ((Nat.mul den den : Nat) : ℝ)) +
      (((Nat.shiftRight (Nat.mul (Nat.mul c dp) dp) 32 : Nat) : ℝ) -
       ((Nat.mul (Nat.mul c dp) dp : Nat) : ℝ) / ((2 ^ 32 : Nat) : ℝ)) / ((Nat.mul den den : Nat) : ℝ) := by
    simp only [nat_mul_eq, Nat.cast_mul]; field_simp [hdenR.ne', h232]; ring
  have hcomb : |((Nat.div (Nat.shiftRight (Nat.mul (Nat.mul c dp) dp) 32) (Nat.mul den den) : Nat) : ℝ) -
      ((c : ℝ) / ((2 ^ 32 : Nat) : ℝ) * ((dp : ℝ) / (den : ℝ)) ^ 2)| ≤ 2 := by
    rw [hsp]; refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos (show (0 : ℝ) < ((Nat.mul den den : Nat) : ℝ) by linarith)]
    have h2' := (div_le_div_of_nonneg_right h2 (by linarith)).trans (div_le_self zero_le_one hd2Ge)
    linarith only [h1, h2']
  have hsc : ((Nat.div (Nat.shiftRight (Nat.mul (Nat.mul c dp) dp) 32) (Nat.mul den den) : Nat) : ℝ) / Q96R -
      (c : ℝ) / (Q : Nat) * ((dp : ℝ) / (den : ℝ)) ^ 2 =
      (((Nat.div (Nat.shiftRight (Nat.mul (Nat.mul c dp) dp) 32) (Nat.mul den den) : Nat) : ℝ) -
       ((c : ℝ) / ((2 ^ 32 : Nat) : ℝ) * ((dp : ℝ) / (den : ℝ)) ^ 2)) / Q96R := by
    rw [hQ96Q]; field_simp [Q96R_pos.ne', h232]
  rw [hsc, abs_div, abs_of_pos Q96R_pos]
  exact div_le_div_of_nonneg_right hcomb Q96R_pos.le

private lemma anchor_hRot {wa : SincWindowAnchor} {φ0TurnsF φ1TurnsF φ2TurnsF : F128}
    (hdenPos : 0 < wa.den) (hpLo100 : 100 * wa.den ≤ wa.pLoWin)
    (hφ0E : φ0TurnsF.Encloses
      ((riemannSiegelThetaApproximant 2 0 ((wa.pLoWin : ℝ) / (wa.den : ℝ)) -
        Real.log (wa.ν : ℝ) / 2 * ((wa.pLoWin : ℝ) / (wa.den : ℝ))) / (2 * Real.pi)))
    (hφ1E : φ1TurnsF.Encloses
      (((1 / 2 * Real.log (((wa.pLoWin : ℝ) / (wa.den : ℝ)) / 2) + 1 / 2) -
        (1 + Real.log Real.pi) / 2 - Real.log (wa.ν : ℝ) / 2) / (2 * Real.pi)))
    (hφ2E : φ2TurnsF.Encloses ((1 / (4 * ((wa.pLoWin : ℝ) / (wa.den : ℝ)))) / (2 * Real.pi)))
    (hPhiB :
      let k0 : Int := (φ0TurnsF.c - (Nat.shiftLeft wa.phi0T96 32 : Int) + (Q / 2 : Int)) / (Q : Int)
      let φ0Diff := ((φ0TurnsF.c - k0 * (Q : Int)) - (Nat.shiftLeft wa.phi0T96 32 : Int)).natAbs + φ0TurnsF.r
      let φ1Diff := (φ1TurnsF.c - (Nat.shiftLeft wa.phi1T96 32 : Int)).natAbs + φ1TurnsF.r
      let φ2Diff := (φ2TurnsF.c - (wa.phi2T128 : Int)).natAbs + φ2TurnsF.r
      let deltaInt := Nat.max 1 (Nat.div (Nat.add (Nat.sub wa.pHiWin wa.pLoWin) (wa.den - 1)) wa.den)
      let tLoInt := Nat.div wa.pLoWin wa.den
      let turnsErr128 := φ0Diff + deltaInt * φ1Diff + deltaInt * deltaInt * φ2Diff + (3 <<< 32)
      let tailErr128 :=
        (Q / (6 * tLoInt * tLoInt * tLoInt) + 1) +
        (2 * deltaInt * Q / (tLoInt * tLoInt) + 1) +
        (Q / (8 * tLoInt) + 1) +
        (deltaInt * deltaInt * deltaInt * Q / (12 * tLoInt * tLoInt) + 1)
      7 * turnsErr128 + tailErr128 ≤ Nat.shiftLeft wa.phiErr48 80) :
    ∀ pNum : Nat, wa.pLoWin ≤ pNum → pNum ≤ wa.pHiWin →
      ‖cn48Val (cosSinTurns48 (evalTurns96 wa (Nat.sub pNum wa.pLoWin))) -
        expI (sincTargetPhase wa.ν ((pNum : ℝ) / (wa.den : ℝ)))‖ ≤
        ((wa.phiErr48 + 137 : Nat) : ℝ) / Q48R := by
  intro pNum hlo hhi
  have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
  have hdenR : (0 : ℝ) < (wa.den : ℝ) := Nat.cast_pos.mpr hdenPos
  set tLoR : ℝ := (wa.pLoWin : ℝ) / (wa.den : ℝ)
  set deltaInt := Nat.max 1 (Nat.div (Nat.add (Nat.sub wa.pHiWin wa.pLoWin) (wa.den - 1)) wa.den)
  set tLoInt := Nat.div wa.pLoWin wa.den
  have htLo100 : 100 ≤ tLoR := by dsimp only [tLoR]; rw [le_div_iff₀ hdenR]; exact_mod_cast hpLo100
  have htLoPos : 0 < tLoR := by linarith only [htLo100]
  have htLoInt100 : 100 ≤ tLoInt := (Nat.le_div_iff_mul_le hdenPos).mpr hpLo100
  have htLoIntLe : (tLoInt : ℝ) ≤ tLoR := by
    dsimp only [tLoInt, tLoR]; rw [le_div_iff₀ hdenR]; exact_mod_cast Nat.div_mul_le_self wa.pLoWin wa.den
  have htLoIntPos : 0 < (tLoInt : ℝ) := by exact_mod_cast (show 0 < tLoInt by omega)
  have hDelta1 : (1 : ℝ) ≤ (deltaInt : ℝ) := by exact_mod_cast (Nat.le_max_left 1 _)
  set dp := Nat.sub pNum wa.pLoWin
  set tR : ℝ := (pNum : ℝ) / (wa.den : ℝ)
  set dt : ℝ := (dp : ℝ) / (wa.den : ℝ)
  have hdtNN : 0 ≤ dt := div_nonneg (Nat.cast_nonneg _) hdenR.le
  have htEq : tR = tLoR + dt := by dsimp only [tR, tLoR, dt, dp]; rw [nat_sub_eq, Nat.cast_sub hlo]; ring
  have hdtLe : dt ≤ (deltaInt : ℝ) := by
    have hdpLe : dp ≤ Nat.sub wa.pHiWin wa.pLoWin := Nat.sub_le_sub_right hhi wa.pLoWin
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hdpLe) hdenR.le).trans (nat_ceil_div_ge _ _ hdenPos)
  have htPos : 0 < tR := by linarith only [htLoPos, htEq, hdtNN]
  set φ2Lo : ℝ := riemannSiegelThetaApproximant 2 0 tLoR - Real.log (wa.ν : ℝ) / 2 * tLoR
  set φ1R : ℝ := (1 / 2 * Real.log (tLoR / 2) + 1 / 2) - (1 + Real.log Real.pi) / 2 - Real.log (wa.ν : ℝ) / 2
  have hlogExtra : ∀ s : ℝ, tLoR ≤ s →
      |s / 4 * Real.log (1 / 16 + s ^ 2 / 4) - s / 2 * Real.log (s / 2)| ≤ 1 / (16 * (tLoInt : ℝ)) := by
    intro s hs
    have hsPos : 0 < s := by linarith only [htLoPos, hs]
    have h4s2Pos : 0 < 1 / (4 * s ^ 2) := div_pos one_pos (mul_pos (by norm_num) (sq_pos_of_pos hsPos))
    have h1pPos : 0 < 1 + 1 / (4 * s ^ 2) := by linarith only [h4s2Pos]
    have hrew : s / 4 * Real.log (1 / 16 + s ^ 2 / 4) - s / 2 * Real.log (s / 2) =
        s / 4 * Real.log (1 + 1 / (4 * s ^ 2)) := by
      have hfac : 1 / 16 + s ^ 2 / 4 = (s / 2) ^ 2 * (1 + 1 / (4 * s ^ 2)) := by field_simp [hsPos.ne']; ring
      rw [hfac, Real.log_mul (sq_pos_of_pos (div_pos hsPos two_pos)).ne' h1pPos.ne', Real.log_pow]; push_cast; ring
    rw [hrew, abs_of_nonneg (mul_nonneg (div_nonneg hsPos.le (by norm_num))
      (Real.log_nonneg (by linarith only [h4s2Pos])))]
    have hlogLe : Real.log (1 + 1 / (4 * s ^ 2)) ≤ 1 / (4 * s ^ 2) := by
      linarith only [Real.log_le_sub_one_of_pos h1pPos]
    calc s / 4 * Real.log (1 + 1 / (4 * s ^ 2)) ≤ s / 4 * (1 / (4 * s ^ 2)) :=
          mul_le_mul_of_nonneg_left hlogLe (div_nonneg hsPos.le (by norm_num))
      _ = 1 / (16 * s) := by field_simp [hsPos.ne']; ring
      _ ≤ 1 / (16 * (tLoInt : ℝ)) :=
          div_le_div_of_nonneg_left zero_le_one (mul_pos (by norm_num) htLoIntPos) (by linarith only [htLoIntLe, hs])
  have hPhaseAnalytic : |sincTargetPhase wa.ν tR - (φ2Lo + φ1R * dt + 1 / (4 * tLoR) * dt ^ 2)| ≤
      1 / (6 * (tLoInt : ℝ) ^ 3) + 2 * (deltaInt : ℝ) / (tLoInt : ℝ) ^ 2 +
      1 / (8 * (tLoInt : ℝ)) + (deltaInt : ℝ) ^ 3 / (12 * (tLoInt : ℝ) ^ 2) := by
    unfold sincTargetPhase
    have hsp : riemannSiegelThetaApproximant 2 0 tR - Real.log (wa.ν : ℝ) / 2 * tR -
        (φ2Lo + φ1R * dt + 1 / (4 * tLoR) * dt ^ 2) =
        ((tR / 4 * Real.log (1 / 16 + tR ^ 2 / 4) - tR / 2 * Real.log (tR / 2)) -
         (tLoR / 4 * Real.log (1 / 16 + tLoR ^ 2 / 4) - tLoR / 2 * Real.log (tLoR / 2))) +
        (tR / 2 * Real.log (tR / 2) - (tLoR / 2 * Real.log (tLoR / 2) +
          (1 / 2 * Real.log (tLoR / 2) + 1 / 2) * dt + 1 / (4 * tLoR) * dt ^ 2)) -
        (constTailTab tR - constTailTab tLoR) := by
      dsimp only [φ2Lo, φ1R]
      rw [thetaApprox_eq_main_sub_constTailTab htPos, thetaApprox_eq_main_sub_constTailTab htLoPos, htEq]; ring
    rw [hsp]
    have hct' : |constTailTab tR - constTailTab tLoR| ≤ 2 * (deltaInt : ℝ) / (tLoInt : ℝ) ^ 2 :=
      (constTailTab_lip htLo100 (by linarith only [htEq, hdtNN]) hDelta1 (by linarith only [htEq, hdtLe])).trans
        (div_le_div_of_nonneg_left (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (sq_pos_of_pos htLoIntPos)
          (pow_le_pow_left₀ htLoIntPos.le htLoIntLe 2))
    have hlogT := half_t_log_taylor2 htLoPos hdtNN; rw [← htEq] at hlogT
    have hlogT' : |tR / 2 * Real.log (tR / 2) - (tLoR / 2 * Real.log (tLoR / 2) +
        (1 / 2 * Real.log (tLoR / 2) + 1 / 2) * dt + 1 / (4 * tLoR) * dt ^ 2)| ≤
        (deltaInt : ℝ) ^ 3 / (12 * (tLoInt : ℝ) ^ 2) :=
      hlogT.trans (div_le_div₀ (pow_nonneg (Nat.cast_nonneg _) 3) (pow_le_pow_left₀ hdtNN hdtLe 3)
        (mul_pos (by norm_num) (sq_pos_of_pos htLoIntPos))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ htLoIntPos.le htLoIntLe 2) (by norm_num)))
    have hE := (abs_sub _ _).trans (add_le_add (hlogExtra tR (by linarith only [htEq, hdtNN])) (hlogExtra tLoR le_rfl))
    have hEalg : 1 / (16 * (tLoInt : ℝ)) + 1 / (16 * (tLoInt : ℝ)) = 1 / (8 * (tLoInt : ℝ)) := by ring
    have hPos6 : (0 : ℝ) < 1 / (6 * (tLoInt : ℝ) ^ 3) := div_pos one_pos (mul_pos (by norm_num) (pow_pos htLoIntPos 3))
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith only [hct', hlogT', hE, hEalg, hPos6]
  set k0 : Int := (φ0TurnsF.c - (Nat.shiftLeft wa.phi0T96 32 : Int) + (Q / 2 : Int)) / (Q : Int)
  set φ0Diff := ((φ0TurnsF.c - k0 * (Q : Int)) - (Nat.shiftLeft wa.phi0T96 32 : Int)).natAbs + φ0TurnsF.r
  set φ1Diff := (φ1TurnsF.c - (Nat.shiftLeft wa.phi1T96 32 : Int)).natAbs + φ1TurnsF.r
  set φ2Diff := (φ2TurnsF.c - (wa.phi2T128 : Int)).natAbs + φ2TurnsF.r
  set turnsErr128 := φ0Diff + deltaInt * φ1Diff + deltaInt * deltaInt * φ2Diff + (3 <<< 32)
  set turnsRaw := Nat.add (Nat.add wa.phi0T96 (Nat.div (Nat.mul wa.phi1T96 dp) wa.den))
    (Nat.div (Nat.shiftRight (Nat.mul (Nat.mul wa.phi2T128 dp) dp) 32) (Nat.mul wa.den wa.den))
  have hturnsLt : evalTurns96 wa dp < 2 ^ 96 := by
    unfold evalTurns96; rw [show MASK96 = 2 ^ 96 - 1 by unfold MASK96; decide, nat_land_mask]
    exact Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))
  have hqMod : (turnsRaw : ℝ) / Q96R = ((evalTurns96 wa dp : Nat) : ℝ) / Q96R + ((turnsRaw / 2 ^ 96 : Nat) : ℝ) := by
    have hmod : evalTurns96 wa dp = turnsRaw % 2 ^ 96 := by
      unfold evalTurns96; rw [show MASK96 = 2 ^ 96 - 1 by unfold MASK96; decide, nat_land_mask]
    rw [hmod]
    have hdR : (turnsRaw : ℝ) = (turnsRaw / 2 ^ 96 : Nat) * Q96R + (turnsRaw % 2 ^ 96 : Nat) := by
      unfold Q96R; exact_mod_cast (by rw [mul_comm]; exact (Nat.div_add_mod turnsRaw (2 ^ 96)).symm)
    rw [hdR, add_div, mul_div_cancel_right₀ _ Q96R_pos.ne', add_comm]
  set qMod := turnsRaw / 2 ^ 96
  have hT0 : |(φ2Lo / (2 * Real.pi) - (k0 : ℝ)) - (wa.phi0T96 : ℝ) / Q96R| ≤ (φ0Diff : ℝ) / (Q : Nat) := by
    have hE := F128.sub_encloses hφ0E (F128.ofInt_encloses k0)
    have hval : (wa.phi0T96 : ℝ) / Q96R = ((Nat.shiftLeft wa.phi0T96 32 : Int) : ℝ) / (Q : Nat) := by
      rw [Int.cast_natCast, nat_shiftLeft_mul, Nat.cast_mul, Q_eq_Q96_mul_pow32_tab, mul_div_mul_right _ _ pow32_ne_zero_tab]
    have hc : (φ0TurnsF.sub (F128.ofInt k0)).c = φ0TurnsF.c - k0 * (Q : Int) := by
      unfold F128.sub F128.ofInt; dsimp only
      rw [Int.shiftLeft_eq, show (2 : Int) ^ BITS = (Q : Int) by unfold Q; rfl]
    have hr : (φ0TurnsF.sub (F128.ofInt k0)).r = φ0TurnsF.r := by unfold F128.sub F128.ofInt; simp
    have h := f128_center_diff_bound hE hval
    rwa [hc, hr] at h
  have hT1 : |φ1R / (2 * Real.pi) - (wa.phi1T96 : ℝ) / Q96R| ≤ (φ1Diff : ℝ) / (Q : Nat) := by
    have hval : (wa.phi1T96 : ℝ) / Q96R = ((Nat.shiftLeft wa.phi1T96 32 : Int) : ℝ) / (Q : Nat) := by
      rw [Int.cast_natCast, nat_shiftLeft_mul, Nat.cast_mul, Q_eq_Q96_mul_pow32_tab, mul_div_mul_right _ _ pow32_ne_zero_tab]
    exact f128_center_diff_bound hφ1E hval
  have hT2 : |(1 / (4 * tLoR)) / (2 * Real.pi) - (wa.phi2T128 : ℝ) / (Q : Nat)| ≤ (φ2Diff : ℝ) / (Q : Nat) :=
    f128_center_diff_bound hφ2E (by rw [Int.cast_natCast])
  have hDiv1 := anchor_div1_err wa.phi1T96 dp wa.den hdenPos
  have hDiv2 := anchor_div2_err wa.phi2T128 dp wa.den hdenPos
  have hTurnsTotal : |(φ2Lo + φ1R * dt + 1 / (4 * tLoR) * dt ^ 2) / (2 * Real.pi) -
      (((evalTurns96 wa dp : Nat) : ℝ) / Q96R + ((k0 + (qMod : Int) : Int) : ℝ))| ≤
      (turnsErr128 : ℝ) / (Q : Nat) := by
    have hraw : (turnsRaw : ℝ) / Q96R = (wa.phi0T96 : ℝ) / Q96R +
        ((Nat.div (Nat.mul wa.phi1T96 dp) wa.den : Nat) : ℝ) / Q96R +
        ((Nat.div (Nat.shiftRight (Nat.mul (Nat.mul wa.phi2T128 dp) dp) 32) (Nat.mul wa.den wa.den) : Nat) : ℝ) / Q96R := by
      dsimp only [turnsRaw]; simp only [nat_add_eq, Nat.cast_add, add_div]
    have hsp : (φ2Lo + φ1R * dt + 1 / (4 * tLoR) * dt ^ 2) / (2 * Real.pi) -
        (((evalTurns96 wa dp : Nat) : ℝ) / Q96R + ((k0 + (qMod : Int) : Int) : ℝ)) =
        ((φ2Lo / (2 * Real.pi) - (k0 : ℝ)) - (wa.phi0T96 : ℝ) / Q96R) +
        (φ1R / (2 * Real.pi) - (wa.phi1T96 : ℝ) / Q96R) * dt +
        ((1 / (4 * tLoR)) / (2 * Real.pi) - (wa.phi2T128 : ℝ) / (Q : Nat)) * dt ^ 2 -
        (((Nat.div (Nat.mul wa.phi1T96 dp) wa.den : Nat) : ℝ) / Q96R - (wa.phi1T96 : ℝ) / Q96R * dt) -
        (((Nat.div (Nat.shiftRight (Nat.mul (Nat.mul wa.phi2T128 dp) dp) 32) (Nat.mul wa.den wa.den) : Nat) : ℝ) / Q96R -
          (wa.phi2T128 : ℝ) / (Q : Nat) * dt ^ 2) := by
      have hdivSp : (φ2Lo + φ1R * dt + 1 / (4 * tLoR) * dt ^ 2) / (2 * Real.pi) =
          φ2Lo / (2 * Real.pi) + φ1R / (2 * Real.pi) * dt + (1 / (4 * tLoR)) / (2 * Real.pi) * dt ^ 2 := by ring
      rw [hdivSp, Int.cast_add, Int.cast_natCast]; linarith only [hqMod, hraw]
    rw [hsp]
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl).trans ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg hdtNN, abs_of_nonneg (sq_nonneg dt)]
    have hm1 := mul_le_mul hT1 hdtLe hdtNN (div_nonneg (Nat.cast_nonneg _) hQR.le)
    have hm2 := mul_le_mul hT2 (pow_le_pow_left₀ hdtNN hdtLe 2) (sq_nonneg dt) (div_nonneg (Nat.cast_nonneg _) hQR.le)
    have h3q : 1 / Q96R + 2 / Q96R = (((3 <<< 32 : Nat) : ℝ)) / (Q : Nat) := by
      rw [Nat.shiftLeft_eq, Nat.cast_mul, Q_eq_Q96_mul_pow32_tab, mul_div_mul_right _ _ pow32_ne_zero_tab]; norm_num
    have hsplit : (turnsErr128 : ℝ) / (Q : Nat) = (φ0Diff : ℝ) / (Q : Nat) +
        (φ1Diff : ℝ) / (Q : Nat) * (deltaInt : ℝ) + (φ2Diff : ℝ) / (Q : Nat) * (deltaInt : ℝ) ^ 2 +
        (((3 <<< 32 : Nat) : ℝ)) / (Q : Nat) := by dsimp only [turnsErr128]; push_cast; ring
    linarith only [hT0, hm1, hm2, hDiv1, hDiv2, h3q, hsplit]
  have hRadDiff : |sincTargetPhase wa.ν tR -
      (2 * Real.pi * ((evalTurns96 wa dp : Nat) : ℝ) / Q96R +
        ((k0 + (qMod : Int) : Int) : ℝ) * (2 * Real.pi))| ≤ (wa.phiErr48 : ℝ) / Q48R := by
    have h2piLt7 : 2 * Real.pi ≤ 7 := by linarith only [Real.pi_lt_d2]
    have h1 : |(φ2Lo + φ1R * dt + 1 / (4 * tLoR) * dt ^ 2) -
        (2 * Real.pi * ((evalTurns96 wa dp : Nat) : ℝ) / Q96R +
          ((k0 + (qMod : Int) : Int) : ℝ) * (2 * Real.pi))| ≤
        ((7 * turnsErr128 : Nat) : ℝ) / (Q : Nat) := by
      have hfac : (φ2Lo + φ1R * dt + 1 / (4 * tLoR) * dt ^ 2) -
          (2 * Real.pi * ((evalTurns96 wa dp : Nat) : ℝ) / Q96R +
            ((k0 + (qMod : Int) : Int) : ℝ) * (2 * Real.pi)) =
          (2 * Real.pi) * ((φ2Lo + φ1R * dt + 1 / (4 * tLoR) * dt ^ 2) / (2 * Real.pi) -
            (((evalTurns96 wa dp : Nat) : ℝ) / Q96R + ((k0 + (qMod : Int) : Int) : ℝ))) := by
        field_simp [Real.pi_ne_zero]
      rw [hfac, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      calc (2 * Real.pi) * _ ≤ 7 * ((turnsErr128 : ℝ) / (Q : Nat)) :=
            mul_le_mul h2piLt7 hTurnsTotal (abs_nonneg _) (by norm_num)
        _ = ((7 * turnsErr128 : Nat) : ℝ) / (Q : Nat) := by push_cast; ring
    have htail1 : 1 / (6 * (tLoInt : ℝ) ^ 3) ≤ ((Q / (6 * tLoInt * tLoInt * tLoInt) + 1 : Nat) : ℝ) / (Q : Nat) := by
      simpa [pow_succ, mul_assoc] using nat_div_Q_bound (num := 1) (den := 6 * tLoInt * tLoInt * tLoInt) (by positivity)
    have htail2 : 2 * (deltaInt : ℝ) / (tLoInt : ℝ) ^ 2 ≤ ((2 * deltaInt * Q / (tLoInt * tLoInt) + 1 : Nat) : ℝ) / (Q : Nat) := by
      simpa [sq, Nat.cast_mul] using nat_div_Q_bound (num := 2 * deltaInt) (den := tLoInt * tLoInt) (by positivity)
    have htail3 : 1 / (8 * (tLoInt : ℝ)) ≤ ((Q / (8 * tLoInt) + 1 : Nat) : ℝ) / (Q : Nat) := by
      simpa [Nat.cast_mul] using nat_div_Q_bound (num := 1) (den := 8 * tLoInt) (by positivity)
    have htail4 : (deltaInt : ℝ) ^ 3 / (12 * (tLoInt : ℝ) ^ 2) ≤
        ((deltaInt * deltaInt * deltaInt * Q / (12 * tLoInt * tLoInt) + 1 : Nat) : ℝ) / (Q : Nat) := by
      simpa [pow_succ, sq, mul_assoc, Nat.cast_mul] using
        nat_div_Q_bound (num := deltaInt * deltaInt * deltaInt) (den := 12 * tLoInt * tLoInt) (by positivity)
    have hPhiLe : ((7 * turnsErr128 + ((Q / (6 * tLoInt * tLoInt * tLoInt) + 1) +
        (2 * deltaInt * Q / (tLoInt * tLoInt) + 1) + (Q / (8 * tLoInt) + 1) +
        (deltaInt * deltaInt * deltaInt * Q / (12 * tLoInt * tLoInt) + 1)) : Nat) : ℝ) / (Q : Nat) ≤
        (wa.phiErr48 : ℝ) / Q48R := by
      rw [show (wa.phiErr48 : ℝ) / Q48R = ((Nat.shiftLeft wa.phiErr48 80 : Nat) : ℝ) / (Q : Nat) by
        rw [nat_shiftLeft_mul, Nat.cast_mul, Q_eq_Q48_mul_pow80_tab, mul_div_mul_right _ _ pow80_ne_zero_tab]]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hPhiB) hQR.le
    have htri := abs_sub_le (sincTargetPhase wa.ν tR) (φ2Lo + φ1R * dt + 1 / (4 * tLoR) * dt ^ 2)
      (2 * Real.pi * ((evalTurns96 wa dp : Nat) : ℝ) / Q96R + ((k0 + (qMod : Int) : Int) : ℝ) * (2 * Real.pi))
    simp only [Nat.cast_add, add_div] at htail1 htail2 htail3 htail4 hPhiLe
    linarith only [htri, hPhaseAnalytic, h1, htail1, htail2, htail3, htail4, hPhiLe]
  have hcsSpec := cosSinTurns48_spec hturnsLt
  have hcsNorm : ‖cn48Val (cosSinTurns48 (evalTurns96 wa dp)) -
      expI (2 * Real.pi * ((evalTurns96 wa dp : Nat) : ℝ) / Q96R)‖ ≤ 137 / Q48R := by
    have hsq : ‖cn48Val (cosSinTurns48 (evalTurns96 wa dp)) -
        expI (2 * Real.pi * ((evalTurns96 wa dp : Nat) : ℝ) / Q96R)‖ ^ 2 ≤ (137 / Q48R) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, cn48Val_re, cn48Val_im, expI_re, expI_im]
      have hr : (n48Val (cosSinTurns48 (evalTurns96 wa dp)).re -
          Real.cos (2 * Real.pi * ((evalTurns96 wa dp : Nat) : ℝ) / Q96R)) ^ 2 ≤ (96 / Q48R) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [mul_div_assoc] using hcsSpec.1) 2
      have hi' : (n48Val (cosSinTurns48 (evalTurns96 wa dp)).im -
          Real.sin (2 * Real.pi * ((evalTurns96 wa dp : Nat) : ℝ) / Q96R)) ^ 2 ≤ (96 / Q48R) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [mul_div_assoc] using hcsSpec.2) 2
      have hq2 : 0 < (1 / Q48R) ^ 2 := by positivity
      nlinarith only [hr, hi', hq2,
        show (96 / Q48R) ^ 2 = 9216 * (1 / Q48R) ^ 2 by ring,
        show (137 / Q48R) ^ 2 = 18769 * (1 / Q48R) ^ 2 by ring]
    exact le_of_sq_le_sq hsq (by positivity)
  have hexpMod : expI (2 * Real.pi * ((evalTurns96 wa dp : Nat) : ℝ) / Q96R) =
      expI (2 * Real.pi * ((evalTurns96 wa dp : Nat) : ℝ) / Q96R +
        ((k0 + (qMod : Int) : Int) : ℝ) * (2 * Real.pi)) :=
    (expI_add_int_mul_twoPi _ (k0 + (qMod : Int))).symm
  have htri := norm_sub_le_norm_sub_add_norm_sub (cn48Val (cosSinTurns48 (evalTurns96 wa dp)))
    (expI (2 * Real.pi * ((evalTurns96 wa dp : Nat) : ℝ) / Q96R)) (expI (sincTargetPhase wa.ν tR))
  rw [hexpMod] at htri hcsNorm
  have hrotD : ‖expI (2 * Real.pi * ((evalTurns96 wa dp : Nat) : ℝ) / Q96R +
        ((k0 + (qMod : Int) : Int) : ℝ) * (2 * Real.pi)) - expI (sincTargetPhase wa.ν tR)‖ ≤
      (wa.phiErr48 : ℝ) / Q48R := by
    rw [norm_sub_rev]; exact (expI_sub_norm_le_abs _ _).trans hRadDiff
  have hcast : ((wa.phiErr48 + 137 : Nat) : ℝ) / Q48R = (wa.phiErr48 : ℝ) / Q48R + 137 / Q48R := by
    push_cast; ring
  linarith only [htri, hcsNorm, hrotD, hcast]

private lemma anchor_hP96 {wa : SincWindowAnchor} {p0F p1F p2F : F128}
    (hν1 : 1 ≤ wa.ν) (hdenPos : 0 < wa.den) (hpLoPos : 0 < wa.pLoWin)
    (huGeNu : (wa.ν : ℝ) ≤ Real.sqrt (((wa.pLoWin : ℝ) / (wa.den : ℝ)) / (2 * Real.pi)))
    (hp0E : p0F.Encloses (Real.sqrt (((wa.pLoWin : ℝ) / (wa.den : ℝ)) / (2 * Real.pi)) - (wa.ν : ℝ)))
    (hp1E : p1F.Encloses (1 / (4 * Real.pi * Real.sqrt (((wa.pLoWin : ℝ) / (wa.den : ℝ)) / (2 * Real.pi)))))
    (hp2E : p2F.Encloses (1 / (32 * Real.pi ^ 2 * Real.sqrt (((wa.pLoWin : ℝ) / (wa.den : ℝ)) / (2 * Real.pi)) ^ 3)))
    (hPB :
      let deltaInt := Nat.max 1 (Nat.div (Nat.add (Nat.sub wa.pHiWin wa.pLoWin) (wa.den - 1)) wa.den)
      let p0Diff := (p0F.c - (Nat.shiftLeft wa.p0_96 32 : Int)).natAbs + p0F.r
      let p1Diff := (p1F.c - (Nat.shiftLeft wa.p1_96 32 : Int)).natAbs + p1F.r
      let p2Diff := (p2F.c - (wa.p2_128 : Int)).natAbs + p2F.r
      let pTayErr128 := deltaInt * deltaInt * deltaInt * Q / (3600 * (wa.ν * wa.ν * wa.ν * wa.ν * wa.ν)) + 1
      p0Diff + deltaInt * p1Diff + deltaInt * deltaInt * p2Diff + (3 <<< 32) + pTayErr128 ≤ (1 <<< 80))
    (hPMonoB :
      let deltaInt := Nat.max 1 (Nat.div (Nat.add (Nat.sub wa.pHiWin wa.pLoWin) (wa.den - 1)) wa.den)
      deltaInt * wa.p2_128 ≤ Nat.shiftLeft wa.p1_96 32) :
    ∀ pNum : Nat, wa.pLoWin ≤ pNum → pNum ≤ wa.pHiWin →
      |((evalP96 wa (Nat.sub pNum wa.pLoWin) : Nat) : ℝ) / Q96R -
        (Real.sqrt (((pNum : ℝ) / (wa.den : ℝ)) / (2 * Real.pi)) - (wa.ν : ℝ))| ≤ 1 / Q48R := by
  intro pNum hlo hhi
  have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
  have hdenR : (0 : ℝ) < (wa.den : ℝ) := Nat.cast_pos.mpr hdenPos
  have hνRPos : (0 : ℝ) < (wa.ν : ℝ) := Nat.cast_pos.mpr hν1
  set tLoR : ℝ := (wa.pLoWin : ℝ) / (wa.den : ℝ)
  have htLoPos : 0 < tLoR := div_pos (Nat.cast_pos.mpr hpLoPos) hdenR
  set deltaInt := Nat.max 1 (Nat.div (Nat.add (Nat.sub wa.pHiWin wa.pLoWin) (wa.den - 1)) wa.den)
  set dp := Nat.sub pNum wa.pLoWin
  set tR : ℝ := (pNum : ℝ) / (wa.den : ℝ)
  set dt : ℝ := (dp : ℝ) / (wa.den : ℝ)
  have hdtNN : 0 ≤ dt := div_nonneg (Nat.cast_nonneg _) hdenR.le
  have htEq : tR = tLoR + dt := by dsimp only [tR, tLoR, dt, dp]; rw [nat_sub_eq, Nat.cast_sub hlo]; ring
  have hdtLe : dt ≤ (deltaInt : ℝ) := by
    have hdpLe : dp ≤ Nat.sub wa.pHiWin wa.pLoWin := Nat.sub_le_sub_right hhi wa.pLoWin
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hdpLe) hdenR.le).trans (nat_ceil_div_ge _ _ hdenPos)
  have hdpLeDelta : dp ≤ deltaInt * wa.den := by
    have h : (dp : ℝ) ≤ (deltaInt : ℝ) * (wa.den : ℝ) := (div_le_iff₀ hdenR).mp hdtLe
    exact_mod_cast h
  have hq2LeL1 : Nat.div (Nat.shiftRight (Nat.mul (Nat.mul wa.p2_128 dp) dp) 32) (Nat.mul wa.den wa.den) ≤
      Nat.div (Nat.mul wa.p1_96 dp) wa.den := by
    have hstep1 : wa.p2_128 * dp * dp ≤ (Nat.shiftLeft wa.p1_96 32) * dp * wa.den := by
      have ha := Nat.mul_le_mul_right dp (Nat.mul_le_mul_left wa.p2_128 hdpLeDelta)
      have hb := Nat.mul_le_mul_right (dp * wa.den) hPMonoB
      calc wa.p2_128 * dp * dp ≤ wa.p2_128 * (deltaInt * wa.den) * dp := ha
        _ = deltaInt * wa.p2_128 * (dp * wa.den) := by ring
        _ ≤ Nat.shiftLeft wa.p1_96 32 * (dp * wa.den) := hb
        _ = Nat.shiftLeft wa.p1_96 32 * dp * wa.den := by ring
    rw [nat_shiftRight_div, nat_mul_eq, nat_mul_eq, nat_mul_eq, nat_mul_eq]
    change (wa.p2_128 * dp * dp / 2 ^ 32) / (wa.den * wa.den) ≤ wa.p1_96 * dp / wa.den
    rw [Nat.div_le_iff_le_mul_add_pred (Nat.mul_pos hdenPos hdenPos)]
    have hsh : wa.p2_128 * dp * dp / 2 ^ 32 ≤ wa.p1_96 * dp * wa.den := by
      rw [Nat.div_le_iff_le_mul_add_pred (Nat.pow_pos (by decide : 0 < 2))]
      rw [nat_shiftLeft_mul] at hstep1; nlinarith only [hstep1]
    have hdivMul : wa.p1_96 * dp * wa.den ≤ wa.den * wa.den * (wa.p1_96 * dp / wa.den) + (wa.den * wa.den - 1) := by
      have hlt := Nat.lt_div_mul_add (a := wa.p1_96 * dp) hdenPos
      have hlt2 : wa.p1_96 * dp * wa.den < (wa.p1_96 * dp / wa.den * wa.den + wa.den) * wa.den :=
        Nat.mul_lt_mul_of_pos_right hlt hdenPos
      have heq : (wa.p1_96 * dp / wa.den * wa.den + wa.den) * wa.den =
          wa.den * wa.den * (wa.p1_96 * dp / wa.den) + wa.den * wa.den := by ring
      rw [heq] at hlt2
      have hsub := Nat.le_sub_one_of_lt hlt2
      rwa [Nat.add_sub_assoc (Nat.mul_pos hdenPos hdenPos)] at hsub
    exact le_trans hsh hdivMul
  have hP96Val : ((evalP96 wa dp : Nat) : ℝ) / Q96R =
      (wa.p0_96 : ℝ) / Q96R +
      ((Nat.div (Nat.mul wa.p1_96 dp) wa.den : Nat) : ℝ) / Q96R -
      ((Nat.div (Nat.shiftRight (Nat.mul (Nat.mul wa.p2_128 dp) dp) 32) (Nat.mul wa.den wa.den) : Nat) : ℝ) / Q96R := by
    unfold evalP96; rw [nat_sub_eq, nat_add_eq, Nat.cast_sub (le_trans hq2LeL1 (Nat.le_add_left _ _)),
      Nat.cast_add, sub_div, add_div]
  set p0Diff := (p0F.c - (Nat.shiftLeft wa.p0_96 32 : Int)).natAbs + p0F.r
  set p1Diff := (p1F.c - (Nat.shiftLeft wa.p1_96 32 : Int)).natAbs + p1F.r
  set p2Diff := (p2F.c - (wa.p2_128 : Int)).natAbs + p2F.r
  set pTayErr128 := deltaInt * deltaInt * deltaInt * Q / (3600 * (wa.ν * wa.ν * wa.ν * wa.ν * wa.ν)) + 1
  have hP0 : |(Real.sqrt (tLoR / (2 * Real.pi)) - (wa.ν : ℝ)) - (wa.p0_96 : ℝ) / Q96R| ≤ (p0Diff : ℝ) / (Q : Nat) := by
    have hval : (wa.p0_96 : ℝ) / Q96R = ((Nat.shiftLeft wa.p0_96 32 : Int) : ℝ) / (Q : Nat) := by
      rw [Int.cast_natCast, nat_shiftLeft_mul, Nat.cast_mul, Q_eq_Q96_mul_pow32_tab, mul_div_mul_right _ _ pow32_ne_zero_tab]
    exact f128_center_diff_bound hp0E hval
  have hP1 : |1 / (4 * Real.pi * Real.sqrt (tLoR / (2 * Real.pi))) - (wa.p1_96 : ℝ) / Q96R| ≤ (p1Diff : ℝ) / (Q : Nat) := by
    have hval : (wa.p1_96 : ℝ) / Q96R = ((Nat.shiftLeft wa.p1_96 32 : Int) : ℝ) / (Q : Nat) := by
      rw [Int.cast_natCast, nat_shiftLeft_mul, Nat.cast_mul, Q_eq_Q96_mul_pow32_tab, mul_div_mul_right _ _ pow32_ne_zero_tab]
    exact f128_center_diff_bound hp1E hval
  have hP2 : |1 / (32 * Real.pi ^ 2 * Real.sqrt (tLoR / (2 * Real.pi)) ^ 3) - (wa.p2_128 : ℝ) / (Q : Nat)| ≤
      (p2Diff : ℝ) / (Q : Nat) := f128_center_diff_bound hp2E (by rw [Int.cast_natCast])
  have hPDiv1 := anchor_div1_err wa.p1_96 dp wa.den hdenPos
  have hPDiv2 := anchor_div2_err wa.p2_128 dp wa.den hdenPos
  have hPTay : |Real.sqrt (tR / (2 * Real.pi)) - (wa.ν : ℝ) -
      ((Real.sqrt (tLoR / (2 * Real.pi)) - (wa.ν : ℝ)) +
        1 / (4 * Real.pi * Real.sqrt (tLoR / (2 * Real.pi))) * dt -
        1 / (32 * Real.pi ^ 2 * Real.sqrt (tLoR / (2 * Real.pi)) ^ 3) * dt ^ 2)| ≤
      (pTayErr128 : ℝ) / (Q : Nat) := by
    have htay := sqrt_div2pi_taylor2 htLoPos hdtNN; dsimp only at htay; rw [← htEq] at htay
    have hpi3 : (3600 : ℝ) ≤ 128 * Real.pi ^ 3 := by
      have h3 : (3.14 : ℝ) ^ 3 ≤ Real.pi ^ 3 := pow_le_pow_left₀ (by norm_num) Real.pi_gt_d2.le 3
      have h3v : (3600 : ℝ) ≤ 128 * (3.14 : ℝ) ^ 3 := by norm_num
      linarith only [h3, h3v]
    have hdenGe : (3600 : ℝ) * (wa.ν : ℝ) ^ 5 ≤ 128 * Real.pi ^ 3 * Real.sqrt (tLoR / (2 * Real.pi)) ^ 5 :=
      mul_le_mul hpi3 (pow_le_pow_left₀ hνRPos.le huGeNu 5) (by positivity) (by positivity)
    have h1 : dt ^ 3 / (128 * Real.pi ^ 3 * Real.sqrt (tLoR / (2 * Real.pi)) ^ 5) ≤
        (deltaInt : ℝ) ^ 3 / (3600 * (wa.ν : ℝ) ^ 5) :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ hdtNN hdtLe 3) (by positivity) hdenGe
    have h2' : (deltaInt : ℝ) ^ 3 / (3600 * (wa.ν : ℝ) ^ 5) ≤ (pTayErr128 : ℝ) / (Q : Nat) := by
      simpa [pTayErr128, pow_succ, mul_assoc, Nat.cast_mul] using
        nat_div_Q_bound (num := deltaInt * deltaInt * deltaInt)
          (den := 3600 * (wa.ν * wa.ν * wa.ν * wa.ν * wa.ν)) (by positivity)
    have hrew : Real.sqrt (tR / (2 * Real.pi)) - (wa.ν : ℝ) -
        ((Real.sqrt (tLoR / (2 * Real.pi)) - (wa.ν : ℝ)) +
          1 / (4 * Real.pi * Real.sqrt (tLoR / (2 * Real.pi))) * dt -
          1 / (32 * Real.pi ^ 2 * Real.sqrt (tLoR / (2 * Real.pi)) ^ 3) * dt ^ 2) =
        Real.sqrt (tR / (2 * Real.pi)) -
        (Real.sqrt (tLoR / (2 * Real.pi)) +
          1 / (4 * Real.pi * Real.sqrt (tLoR / (2 * Real.pi))) * dt -
          1 / (32 * Real.pi ^ 2 * Real.sqrt (tLoR / (2 * Real.pi)) ^ 3) * dt ^ 2) := by ring
    rw [hrew]; linarith only [htay, h1, h2']
  have hsp : ((evalP96 wa dp : Nat) : ℝ) / Q96R - (Real.sqrt (tR / (2 * Real.pi)) - (wa.ν : ℝ)) =
      -(((Real.sqrt (tLoR / (2 * Real.pi)) - (wa.ν : ℝ)) - (wa.p0_96 : ℝ) / Q96R) +
        (1 / (4 * Real.pi * Real.sqrt (tLoR / (2 * Real.pi))) - (wa.p1_96 : ℝ) / Q96R) * dt -
        (1 / (32 * Real.pi ^ 2 * Real.sqrt (tLoR / (2 * Real.pi)) ^ 3) - (wa.p2_128 : ℝ) / (Q : Nat)) * dt ^ 2 -
        (((Nat.div (Nat.mul wa.p1_96 dp) wa.den : Nat) : ℝ) / Q96R - (wa.p1_96 : ℝ) / Q96R * dt) +
        (((Nat.div (Nat.shiftRight (Nat.mul (Nat.mul wa.p2_128 dp) dp) 32) (Nat.mul wa.den wa.den) : Nat) : ℝ) / Q96R -
          (wa.p2_128 : ℝ) / (Q : Nat) * dt ^ 2) +
        (Real.sqrt (tR / (2 * Real.pi)) - (wa.ν : ℝ) -
          ((Real.sqrt (tLoR / (2 * Real.pi)) - (wa.ν : ℝ)) +
            1 / (4 * Real.pi * Real.sqrt (tLoR / (2 * Real.pi))) * dt -
            1 / (32 * Real.pi ^ 2 * Real.sqrt (tLoR / (2 * Real.pi)) ^ 3) * dt ^ 2))) := by
    rw [hP96Val]; ring
  rw [hsp, abs_neg]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl).trans ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg hdtNN, abs_of_nonneg (sq_nonneg dt)]
  have hm1 := mul_le_mul hP1 hdtLe hdtNN (div_nonneg (Nat.cast_nonneg _) hQR.le)
  have hm2 := mul_le_mul hP2 (pow_le_pow_left₀ hdtNN hdtLe 2) (sq_nonneg dt) (div_nonneg (Nat.cast_nonneg _) hQR.le)
  have h3q : 1 / Q96R + 2 / Q96R = (((3 <<< 32 : Nat) : ℝ)) / (Q : Nat) := by
    rw [Nat.shiftLeft_eq, Nat.cast_mul, Q_eq_Q96_mul_pow32_tab, mul_div_mul_right _ _ pow32_ne_zero_tab]; norm_num
  have hPLe : ((p0Diff + deltaInt * p1Diff + deltaInt * deltaInt * p2Diff + (3 <<< 32) + pTayErr128 : Nat) : ℝ) / (Q : Nat) ≤
      1 / Q48R := by
    rw [show (1 : ℝ) / Q48R = ((1 <<< 80 : Nat) : ℝ) / (Q : Nat) by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Q_eq_Q48_mul_pow80_tab, one_div]; field_simp [Q48R_pos.ne', pow80_ne_zero_tab]]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hPB) hQR.le
  have hsplit : ((p0Diff + deltaInt * p1Diff + deltaInt * deltaInt * p2Diff + (3 <<< 32) + pTayErr128 : Nat) : ℝ) / (Q : Nat) =
      (p0Diff : ℝ) / (Q : Nat) + (p1Diff : ℝ) / (Q : Nat) * (deltaInt : ℝ) +
      (p2Diff : ℝ) / (Q : Nat) * (deltaInt : ℝ) ^ 2 +
      (((3 <<< 32 : Nat) : ℝ)) / (Q : Nat) + (pTayErr128 : ℝ) / (Q : Nat) := by push_cast; ring
  linarith only [hP0, hm1, hm2, hPDiv1, hPDiv2, hPTay, h3q, hPLe, hsplit]

/-- Soundness of `checkSincWindowAnchor`: ONCE verified in `F128` (`~0.1 s` per window),
    discharges EVERY analytic invariant (`Nyq`, `hT16`, `hFloor`, `errRS0`, `t^{-1/4}`,
    quadratic turns96 phase `rot`, quadratic `p96`, and nudge Lipschitz slope) across
    ALL endpoints in `[wa.pLoWin/wa.den, wa.pHiWin/wa.den]`! -/
theorem checkSincWindowAnchor_sound {a : ThetaAnchor} {logNu : F128} {wa : SincWindowAnchor}
    (ha : a.Valid) (hlogNu : logNu.Encloses (Real.log (wa.ν : ℝ)))
    (hok : checkSincWindowAnchor a logNu wa = true) :
    wa.Valid := by
  unfold checkSincWindowAnchor at hok
  obtain ⟨hG, hO3⟩ := (Bool.and_eq_true _ _).mp hok
  obtain ⟨gLo, gHi, θLo, hgLo, hgHi, hθLo, hM1⟩ := opt3Bind_true hO3
  dsimp only at hM1
  obtain ⟨hRS, hO2⟩ := (Bool.and_eq_true _ _).mp hM1
  obtain ⟨l1p, invULo, hl1p, hinvU, hM2⟩ := opt2Bind_true hO2
  simp only [Bool.and_eq_true] at hG hM2
  simp only [Bool.and_eq_true, beq_iff_eq] at hRS
  have hν1 : 1 ≤ wa.ν := Nat.le_of_ble_eq_true hG.1.1.1.1.1.1.1.1.1.1
  have hνMax : wa.ν ≤ 70805 := Nat.le_of_ble_eq_true hG.1.1.1.1.1.1.1.1.1.2
  have hh1 : 1 ≤ wa.hNum := Nat.le_of_ble_eq_true hG.1.1.1.1.1.1.1.1.2
  have hdenPos : 0 < wa.den := Nat.le_of_ble_eq_true hG.1.1.1.1.1.1.1.2
  have htShift : wa.tShift ≤ 80 := Nat.le_of_ble_eq_true hG.1.1.1.1.1.1.2
  have hWinOrd : wa.pLoWin ≤ wa.pHiWin := Nat.le_of_ble_eq_true hG.1.1.1.1.1.2
  have hpLo100 : 100 * wa.den ≤ wa.pLoWin := Nat.le_of_ble_eq_true hG.1.1.1.1.2
  have hpLoPos : 0 < wa.pLoWin := by omega
  have hTnqLe : wa.tNegQuarter48 ≤ Q48 := Nat.le_of_ble_eq_true hG.1.2
  have hNyq := checkNyq128_sound_tab hlogNu hG.2
  obtain ⟨⟨⟨⟨hgLoν, hgHiν⟩, hErrRSB⟩, hTnqLoB⟩, hTnqHiB⟩ := hRS
  obtain ⟨⟨⟨hPhiB, hPB⟩, hPMonoB⟩, hLipB⟩ := hM2
  set tLoR : ℝ := (wa.pLoWin : ℝ) / (wa.den : ℝ)
  set tHiR : ℝ := (wa.pHiWin : ℝ) / (wa.den : ℝ)
  have hdenR : (0 : ℝ) < (wa.den : ℝ) := Nat.cast_pos.mpr hdenPos
  have htLoPos : 0 < tLoR := div_pos (Nat.cast_pos.mpr hpLoPos) hdenR
  have hνRPos : (0 : ℝ) < (wa.ν : ℝ) := Nat.cast_pos.mpr hν1
  have htLoFE : (F128.ofRat false wa.pLoWin wa.den).Encloses tLoR := by
    simpa [tLoR, sfrac_false_div] using F128.ofRat_encloses hdenPos false (a := wa.pLoWin)
  have htHiFE : (F128.ofRat false wa.pHiWin wa.den).Encloses tHiR := by
    simpa [tHiR, sfrac_false_div] using F128.ofRat_encloses hdenPos false (a := wa.pHiWin)
  have hGeomLo := computeRSGeom_spec htLoFE hgLo
  have hGeomHi := computeRSGeom_spec htHiFE hgHi
  have hQR : (0 : ℝ) < (Q : Nat) := by exact_mod_cast q_pos
  have hT16 : ∀ t : ℝ, tLoR ≤ t → t ≤ tHiR → 16 ≤ t / (2 * Real.pi) := fun t h1 _ =>
    hGeomLo.1.trans (div_le_div_of_nonneg_right h1 (by positivity))
  have hFloor : ∀ t : ℝ, tLoR ≤ t → t ≤ tHiR → Nat.floor (Real.sqrt (t / (2 * Real.pi))) = wa.ν := by
    intro t h1 h2
    have hlo : Nat.floor (Real.sqrt (tLoR / (2 * Real.pi))) ≤ Nat.floor (Real.sqrt (t / (2 * Real.pi))) :=
      Nat.floor_mono (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h1 (by positivity)))
    have hhi : Nat.floor (Real.sqrt (t / (2 * Real.pi))) ≤ Nat.floor (Real.sqrt (tHiR / (2 * Real.pi))) :=
      Nat.floor_mono (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h2 (by positivity)))
    rw [hGeomLo.2.1, hgLoν] at hlo; rw [hGeomHi.2.1, hgHiν] at hhi; omega
  have hErrRS0 : ∀ t : ℝ, tLoR ≤ t → t ≤ tHiR → hardyZErrorBoundRS₀ t ≤ (wa.errRS0_48 : ℝ) / Q48R := by
    intro t h1 _
    have hanti := hardyZErrorBoundRS₀_antitone htLoPos h1
    have hleR : (gLo.errBound : ℝ) / (Q : Nat) ≤ (wa.errRS0_48 : ℝ) / Q48R := by
      rw [show (wa.errRS0_48 : ℝ) / Q48R = ((Nat.shiftLeft wa.errRS0_48 80 : Nat) : ℝ) / (Q : Nat) by
        rw [nat_shiftLeft_mul, Nat.cast_mul, Q_eq_Q48_mul_pow80_tab, mul_div_mul_right _ _ pow80_ne_zero_tab]]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_ble_eq_true hErrRSB)) hQR.le
    exact hanti.trans (hGeomLo.2.2.2.2.trans hleR)
  have hTnq := anchor_hTnq hdenPos hpLoPos hGeomLo.2.2.2.1 hGeomHi.2.2.2.1
    (Nat.le_of_ble_eq_true hTnqLoB) (Nat.le_of_ble_eq_true hTnqHiB)
  have hLip := anchor_hLip hν1 hdenPos hlogNu (Nat.le_of_ble_eq_true hLipB)
  have hinvTLoE : ((F128.ofInt wa.den).divNat wa.pLoWin).Encloses tLoR⁻¹ := by
    have h := F128.divNat_encloses hpLoPos (F128.ofInt_encloses wa.den)
    convert h using 1; dsimp only [tLoR]; rw [Int.cast_natCast, inv_div]
  have hp0E : gLo.p.Encloses (Real.sqrt (tLoR / (2 * Real.pi)) - (wa.ν : ℝ)) := by
    simpa [hgLoν] using hGeomLo.2.2.1
  have huLoE : ((F128.ofInt wa.ν).add gLo.p).Encloses (Real.sqrt (tLoR / (2 * Real.pi))) := by
    have h := F128.add_encloses (F128.ofInt_encloses wa.ν) hp0E
    convert h using 1; rw [Int.cast_natCast]; ring
  have hinvULoE : invULo.Encloses (Real.sqrt (tLoR / (2 * Real.pi)))⁻¹ := F128.invPos_encloses huLoE hinvU
  have hpOverNuE : (gLo.p.mul ((F128.ofInt 1).divNat wa.ν)).Encloses
      ((Real.sqrt (tLoR / (2 * Real.pi)) - (wa.ν : ℝ)) / (wa.ν : ℝ)) := by
    have h1 := F128.divNat_encloses hν1 (F128.ofInt_encloses 1)
    have h2 := F128.mul_encloses hp0E h1
    convert h2 using 1; rw [Int.cast_one, one_div, div_eq_mul_inv]
  have hl1pE := log1p128_encloses hpOverNuE hl1p
  have hlogRel : Real.log (wa.ν : ℝ) / 2 +
      Real.log (1 + (Real.sqrt (tLoR / (2 * Real.pi)) - (wa.ν : ℝ)) / (wa.ν : ℝ)) =
      (1 / 2 * Real.log (tLoR / 2) + 1 / 2) - (1 + Real.log Real.pi) / 2 - Real.log (wa.ν : ℝ) / 2 := by
    have huPos : 0 < Real.sqrt (tLoR / (2 * Real.pi)) := Real.sqrt_pos.mpr (by positivity)
    have h1p : 1 + (Real.sqrt (tLoR / (2 * Real.pi)) - (wa.ν : ℝ)) / (wa.ν : ℝ) =
        Real.sqrt (tLoR / (2 * Real.pi)) / (wa.ν : ℝ) := by field_simp [hνRPos.ne']; ring
    rw [h1p, Real.log_div huPos.ne' hνRPos.ne', Real.log_sqrt (by positivity),
      Real.log_div htLoPos.ne' (by positivity), Real.log_div htLoPos.ne' (by norm_num),
      Real.log_mul (by norm_num) Real.pi_ne_zero]; ring
  have hθLoE := thetaApprox128_encloses ha htLoPos htLoFE hθLo
  have hφ0E : ((θLo.sub ((logNu.divPow2 1).mul (F128.ofRat false wa.pLoWin wa.den))).mul invTwoPiF).Encloses
      ((riemannSiegelThetaApproximant 2 0 tLoR - Real.log (wa.ν : ℝ) / 2 * tLoR) / (2 * Real.pi)) := by
    have h1 := F128.sub_encloses hθLoE (F128.mul_encloses (F128.divPow2_encloses 1 hlogNu) htLoFE)
    have h2 := F128.mul_encloses h1 invTwoPiF_encloses
    convert h2 using 1; norm_num; ring
  have hφ1E : (((logNu.divPow2 1).add l1p).mul invTwoPiF).Encloses
      (((1 / 2 * Real.log (tLoR / 2) + 1 / 2) - (1 + Real.log Real.pi) / 2 - Real.log (wa.ν : ℝ) / 2) / (2 * Real.pi)) := by
    have h1 := F128.add_encloses (F128.divPow2_encloses 1 hlogNu) hl1pE
    have h2 := F128.mul_encloses h1 invTwoPiF_encloses
    convert h2 using 1; rw [← hlogRel]; norm_num; ring
  have hφ2E : ((invTwoPiF.mul ((F128.ofInt wa.den).divNat wa.pLoWin)).divPow2 2).Encloses
      ((1 / (4 * tLoR)) / (2 * Real.pi)) := by
    have h1 := F128.divPow2_encloses 2 (F128.mul_encloses invTwoPiF_encloses hinvTLoE)
    convert h1 using 1; field_simp [Real.pi_ne_zero, htLoPos.ne']; ring
  have hRot := anchor_hRot hdenPos hpLo100 hφ0E hφ1E hφ2E (Nat.le_of_ble_eq_true hPhiB)
  have huGeNu : (wa.ν : ℝ) ≤ Real.sqrt (tLoR / (2 * Real.pi)) := by
    rw [← hgLoν, ← hGeomLo.2.1]; exact Nat.floor_le (Real.sqrt_nonneg _)
  have hsqrtPos : 0 < Real.sqrt (tLoR / (2 * Real.pi)) :=
    Real.sqrt_pos.mpr (div_pos htLoPos (mul_pos two_pos Real.pi_pos))
  have hp1E : ((invTwoPiF.mul invULo).divPow2 1).Encloses (1 / (4 * Real.pi * Real.sqrt (tLoR / (2 * Real.pi)))) := by
    have h := F128.divPow2_encloses 1 (F128.mul_encloses invTwoPiF_encloses hinvULoE)
    convert h using 1; field_simp [Real.pi_ne_zero, hsqrtPos.ne']; ring
  have hp2E : (((invTwoPiF.mul invTwoPiF).mul ((invULo.mul invULo).mul invULo)).divPow2 3).Encloses
      (1 / (32 * Real.pi ^ 2 * Real.sqrt (tLoR / (2 * Real.pi)) ^ 3)) := by
    have hu3E : ((invULo.mul invULo).mul invULo).Encloses ((Real.sqrt (tLoR / (2 * Real.pi)))⁻¹ ^ 3) := by
      have h3 := F128.mul_encloses (F128.mul_encloses hinvULoE hinvULoE) hinvULoE
      convert h3 using 1; ring
    have h := F128.divPow2_encloses 3 (F128.mul_encloses (F128.mul_encloses invTwoPiF_encloses invTwoPiF_encloses) hu3E)
    convert h using 1; field_simp [Real.pi_ne_zero, hsqrtPos.ne']; ring
  have hP96 := anchor_hP96 hν1 hdenPos hpLoPos huGeNu hp0E hp1E hp2E
    (Nat.le_of_ble_eq_true hPB) (Nat.le_of_ble_eq_true hPMonoB)
  exact ⟨hν1, hνMax, hh1, hdenPos, htShift, hWinOrd, hNyq, hT16, hFloor, hErrRS0, hTnqLe, hTnq, hRot, hP96, hLip⟩

end WindowAnchorProof

/-! ### 5. Pure-`Nat` Per-Endpoint & Per-Bracket Tabulated Sinc Verifiers (`< 10 ms/zero`!) -/

section TabSincVerifier

/-- Compact pure-`Nat` certificate for ONE tabulated 26-pt Gaussian-sinc zero bracket!
    Notice ZERO weights (`wLo`/`wHi`), ZERO rotations (`rotLo`/`rotHi`), and ZERO RS corrections
    (`corrLo`/`corrHi`) need to be stored: all are computed on the fly in pure `Nat` (`~3–8 ms/zero`)! -/
structure SincTabBracket where
  pLo : Nat
  pHi : Nat
  uFloorLo : Nat
  uFloorHi : Nat
  mStartLo : Nat
  mStartHi : Nat
  sGridLo : List CN48
  sGridHi : List CN48
  errBound48 : Nat
  initNeg : Bool
  deriving Inhabited

/-- Pure-`Nat` helper: `|n48Val x| * Q48` in `Nat`. -/
@[inline] def n48Abs48 (x : Nat) : Nat :=
  if Nat.blt x B48 then Nat.sub B48 x else Nat.sub x B48

/-- Pure-`Nat` upper bound `∑ (|s.re| + |s.im|)` in Q48 units, plus `∑ |w|`, plus `∑ (|s.re|+|s.im|) * |w|`. -/
def sumNormStats48 : List CN48 → List Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | [], _, sumS, sumW, sumProd => (sumS, sumW, sumProd)
  | s :: ss, w :: ws, sumS, sumW, sumProd =>
    let sAbs := Nat.add (n48Abs48 s.re) (n48Abs48 s.im)
    let wAbs := n48Abs48 w
    let prod := Nat.add (Nat.shiftRight (Nat.mul sAbs wAbs) 48) 1
    sumNormStats48 ss ws (Nat.add sumS sAbs) (Nat.add sumW wAbs) (Nat.add sumProd prod)
  | _, _, sumS, sumW, sumProd => (sumS, sumW, sumProd)

/-- Ultra-fast pure-`Nat` 26-pt Gaussian-sinc endpoint verifier driven by a pre-verified
    `SincWindowAnchor`: ZERO `F128` calls, ZERO `cosSin128`, ZERO `expNeg128`, ZERO `thetaApprox128`! -/
def checkSincTabQ48Endpoint (wa : SincWindowAnchor) (pNum uFloor mStart : Nat)
    (sGrid : List CN48) (errBound48 : Nat) (wantNeg : Bool) : Bool :=
  (Nat.ble wa.pLoWin pNum && Nat.ble pNum wa.pHiWin &&
   Nat.ble 12 uFloor && (mStart == Nat.sub (Nat.add uFloor 1) 13) &&
   (sGrid.length == 26)) &&
  let pShift := Nat.shiftLeft pNum wa.tShift
  let t0Den := Nat.mul wa.t0Num wa.den
  let hDen := Nat.mul wa.hNum wa.den
  Nat.ble t0Den pShift &&
  let diff := Nat.sub pShift t0Den
  let loU := Nat.mul uFloor hDen
  let hiU := Nat.mul (Nat.add uFloor 1) hDen
  (Nat.ble loU diff && Nat.blt diff hiU) &&
  let remU := Nat.sub diff loU
  let uFrac48 := Nat.div (Nat.shiftLeft remU 48) hDen
  let wGrid := evalWeights26Q48 uFrac48
  let dp := Nat.sub pNum wa.pLoWin
  let rot := cosSinTurns48 (evalTurns96 wa dp)
  let p96 := evalP96 wa dp
  opt1Bind (correctionN48 p96) fun corrRaw =>
    let tnqN48 := if wa.ν % 2 == 0 then Nat.sub B48 wa.tNegQuarter48 else Nat.add B48 wa.tNegQuarter48
    let corrTerm := n48Mul tnqN48 corrRaw
    let corrAbs48 := n48Abs48 corrTerm
    let corrRawAbs48 := n48Abs48 corrRaw
    let sHat := evalSincSum48 sGrid wGrid
    let sHatAbs48 := Nat.add (n48Abs48 sHat.re) (n48Abs48 sHat.im)
    let stats := sumNormStats48 sGrid wGrid 0 0 0
    let sumS48 := stats.1
    let sumW48 := stats.2.1
    let sumProd48 := stats.2.2
    let rotErr48 := Nat.add wa.phiErr48 137
    (Nat.ble (Nat.add sumProd48 26) (Nat.mul 2000 Q48) &&
     Nat.ble sHatAbs48 (Nat.mul 1000 Q48) &&
     Nat.ble rotErr48 (Nat.div Q48 20) &&
     Nat.ble corrAbs48 (Nat.mul 10 Q48) &&
     Nat.ble corrRawAbs48 (Nat.mul 100 Q48)) &&
    let sumPhi48 := Nat.add sumW48 (Nat.mul 26 EPS_WEIGHT_TAB48)
    let tGrid := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul 2 wa.epsGrid48) sumPhi48) 48) 2
    let tWeight := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul 2 EPS_WEIGHT_TAB48) sumS48) 48) 110
    let tTrunc := Nat.add (Nat.div (Nat.mul 222 Q48) 10000000) 2
    let tRot := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul 2 rotErr48) sHatAbs48) 48) 2
    let epsCorr48 :=
      Nat.add (Nat.add
        (Nat.add (Nat.shiftRight (Nat.mul wa.tNegQuarter48 (1 <<< 28)) 48) 2)
        (Nat.add (Nat.shiftRight (Nat.mul (Nat.add corrRawAbs48 (1 <<< 28)) wa.tNegQuarterErr48) 48) 2))
        1
    let tRS := Nat.add epsCorr48 wa.errRS0_48
    let totErr := Nat.add (Nat.add (Nat.add (Nat.add tGrid tWeight) tTrunc) tRot) tRS
    Nat.ble totErr errBound48 &&
      checkSincEndpoint48 sGrid wGrid rot corrTerm errBound48 wantNeg

/-- Ultra-fast pure-`Nat` 26-pt Gaussian-sinc bracket verifier (`checkSincTabQ48Endpoint` × 2)! -/
def checkSincTabQ48Bracket (wa : SincWindowAnchor) (b : SincTabBracket) : Bool :=
  Nat.ble b.pLo b.pHi &&
    checkSincTabQ48Endpoint wa b.pLo b.uFloorLo b.mStartLo b.sGridLo b.errBound48 b.initNeg &&
    checkSincTabQ48Endpoint wa b.pHi b.uFloorHi b.mStartHi b.sGridHi b.errBound48 (!b.initNeg)

end TabSincVerifier

section TabSincSound

private lemma n48Abs48_val (x : Nat) : |n48Val x| = (n48Abs48 x : ℝ) / Q48R := by
  unfold n48Val B48R n48Abs48
  rw [abs_div, abs_of_pos Q48R_pos]
  by_cases h : x < B48
  · rw [Nat.blt_eq.mpr h, ite_eq_left_iff.mpr (by intro h'; exact absurd rfl h'), nat_sub_eq, Nat.cast_sub h.le,
      abs_of_neg (by linarith [show (x : ℝ) < (B48 : ℝ) by exact_mod_cast h])]; ring
  · have hge : B48 ≤ x := Nat.le_of_not_lt h
    rw [Bool.eq_false_iff.mpr (fun hc => h (Nat.blt_eq.mp hc)), ite_eq_right_iff.mpr (by intro h'; cases h'),
      nat_sub_eq, Nat.cast_sub hge,
      abs_of_nonneg (by linarith [show (B48 : ℝ) ≤ (x : ℝ) by exact_mod_cast hge])]

private lemma cn48_norm_le_abs48 (z : CN48) :
    ‖cn48Val z‖ ≤ ((Nat.add (n48Abs48 z.re) (n48Abs48 z.im) : Nat) : ℝ) / Q48R := by
  have h1 := Complex.norm_le_abs_re_add_abs_im (cn48Val z)
  rw [cn48Val_re, cn48Val_im, n48Abs48_val, n48Abs48_val, ← add_div] at h1
  simpa [nat_add_eq, Nat.cast_add] using h1

private lemma sumNormStats48_spec :
    ∀ (ss : List CN48) (ws : List Nat) (aS aW aP : Nat) (hlen : ss.length = ws.length),
      let res := sumNormStats48 ss ws aS aW aP
      (aS : ℝ) / Q48R + (∑ j : Fin ss.length, ‖cn48Val (ss[j.1]'j.2)‖) ≤ (res.1 : ℝ) / Q48R ∧
      (aW : ℝ) / Q48R + (∑ j : Fin ws.length, |n48Val (ws[j.1]'j.2)|) ≤ (res.2.1 : ℝ) / Q48R ∧
      (aP : ℝ) / Q48R + (∑ j : Fin ss.length, ‖cn48Val (ss[j.1]'j.2)‖ * |n48Val (ws[j.1]'(hlen ▸ j.2))|) ≤
        (res.2.2 : ℝ) / Q48R
  | [], [], aS, aW, aP, _ => by simp [sumNormStats48]
  | s :: ss, w :: ws, aS, aW, aP, hlen => by
    have hlen' : ss.length = ws.length := by simpa using hlen
    set sAbs := Nat.add (n48Abs48 s.re) (n48Abs48 s.im)
    set wAbs := n48Abs48 w
    set prod := Nat.add (Nat.shiftRight (Nat.mul sAbs wAbs) 48) 1
    have ih := sumNormStats48_spec ss ws (Nat.add aS sAbs) (Nat.add aW wAbs) (Nat.add aP prod) hlen'
    have hS : ‖cn48Val s‖ ≤ (sAbs : ℝ) / Q48R := cn48_norm_le_abs48 s
    have hW : |n48Val w| = (wAbs : ℝ) / Q48R := n48Abs48_val w
    have hP : ‖cn48Val s‖ * |n48Val w| ≤ (prod : ℝ) / Q48R := by
      have hm := mul_le_mul hS (le_of_eq hW) (abs_nonneg _) (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le)
      have hsh := abs_nat_shiftRight_sub_le (Nat.mul sAbs wAbs) 48
      have hlo : ((Nat.mul sAbs wAbs : Nat) : ℝ) / ((2 ^ 48 : Nat) : ℝ) ≤ (prod : ℝ) := by
        dsimp only [prod]; rw [nat_add_eq, Nat.cast_add, Nat.cast_one]; linarith [(abs_le.mp hsh).1]
      have hq : ((2 ^ 48 : Nat) : ℝ) = Q48R := rfl
      refine hm.trans ?_
      rw [div_mul_div_comm, ← Nat.cast_mul, ← hq, ← div_div]
      exact div_le_div_of_nonneg_right hlo Q48R_pos.le
    unfold sumNormStats48
    refine ⟨?_, ?_, ?_⟩
    · rw [show (∑ j : Fin (s :: ss).length, ‖cn48Val ((s :: ss)[j.1]'j.2)‖) =
          ‖cn48Val s‖ + ∑ j : Fin ss.length, ‖cn48Val (ss[j.1]'j.2)‖ from
          Fin.sum_univ_succ (n := ss.length) (f := fun j : Fin (ss.length + 1) => ‖cn48Val ((s :: ss)[j.1]'j.2)‖)]
      have h1 : ((Nat.add aS sAbs : Nat) : ℝ) / Q48R = (aS : ℝ) / Q48R + (sAbs : ℝ) / Q48R := by
        rw [nat_add_eq, Nat.cast_add, add_div]
      linarith only [ih.1, hS, h1]
    · rw [show (∑ j : Fin (w :: ws).length, |n48Val ((w :: ws)[j.1]'j.2)|) =
          |n48Val w| + ∑ j : Fin ws.length, |n48Val (ws[j.1]'j.2)| from
          Fin.sum_univ_succ (n := ws.length) (f := fun j : Fin (ws.length + 1) => |n48Val ((w :: ws)[j.1]'j.2)|)]
      have h1 : ((Nat.add aW wAbs : Nat) : ℝ) / Q48R = (aW : ℝ) / Q48R + (wAbs : ℝ) / Q48R := by
        rw [nat_add_eq, Nat.cast_add, add_div]
      linarith only [ih.2.1, hW, h1]
    · rw [show (∑ j : Fin (s :: ss).length, ‖cn48Val ((s :: ss)[j.1]'j.2)‖ * |n48Val ((w :: ws)[j.1]'(hlen ▸ j.2))|) =
          ‖cn48Val s‖ * |n48Val w| + ∑ j : Fin ss.length, ‖cn48Val (ss[j.1]'j.2)‖ * |n48Val (ws[j.1]'(hlen' ▸ j.2))| from
          Fin.sum_univ_succ (n := ss.length) (f := fun j : Fin (ss.length + 1) => ‖cn48Val ((s :: ss)[j.1]'j.2)‖ * |n48Val ((w :: ws)[j.1]'(hlen ▸ j.2))|)]
      have h1 : ((Nat.add aP prod : Nat) : ℝ) / Q48R = (aP : ℝ) / Q48R + (prod : ℝ) / Q48R := by
        rw [nat_add_eq, Nat.cast_add, add_div]
      linarith only [ih.2.2, hP, h1]
  | [], _ :: _, _, _, _, hlen => by simp at hlen
  | _ :: _, [], _, _, _, hlen => by simp at hlen

private lemma q48_mul_shift_le (a b : Nat) :
    ((a : ℝ) / Q48R) * ((b : ℝ) / Q48R) ≤ ((Nat.add (Nat.shiftRight (Nat.mul a b) 48) 2 : Nat) : ℝ) / Q48R := by
  have hsh := abs_nat_shiftRight_sub_le (Nat.mul a b) 48
  have hlo : ((Nat.mul a b : Nat) : ℝ) / ((2 ^ 48 : Nat) : ℝ) ≤
      ((Nat.add (Nat.shiftRight (Nat.mul a b) 48) 2 : Nat) : ℝ) := by
    rw [nat_add_eq, Nat.cast_add, Nat.cast_ofNat]; linarith [(abs_le.mp hsh).1]
  rw [div_mul_div_comm, ← Nat.cast_mul, show Q48R = ((2 ^ 48 : Nat) : ℝ) from rfl, ← div_div]
  exact div_le_div_of_nonneg_right hlo Q48R_pos.le

private lemma q48_two_mul_shift_le (a b : Nat) :
    2 * ((a : ℝ) / Q48R) * ((b : ℝ) / Q48R) ≤
      ((Nat.add (Nat.shiftRight (Nat.mul (Nat.mul 2 a) b) 48) 2 : Nat) : ℝ) / Q48R := by
  have h := q48_mul_shift_le (Nat.mul 2 a) b
  have hlhs : ((Nat.mul 2 a : Nat) : ℝ) / Q48R * ((b : ℝ) / Q48R) = 2 * ((a : ℝ) / Q48R) * ((b : ℝ) / Q48R) := by
    rw [nat_mul_eq, Nat.cast_mul, Nat.cast_ofNat]; ring
  rwa [hlhs] at h

private lemma n48Val_signedTnq {ν tnq48 : Nat} (hle : tnq48 ≤ Q48) :
    n48Val (if ν % 2 == 0 then Nat.sub B48 tnq48 else Nat.add B48 tnq48) =
      -((-1 : ℝ) ^ ν) * ((tnq48 : ℝ) / Q48R) := by
  have hBge : tnq48 ≤ B48 := le_trans hle (by unfold Q48 B48; decide)
  by_cases he : ν % 2 = 0
  · have hbeq : (ν % 2 == 0) = true := beq_iff_eq.mpr he
    have hev : Even ν := Nat.even_iff.mpr he
    simp only [hbeq, ↓reduceIte, hev.neg_one_pow]
    unfold n48Val B48R; rw [nat_sub_eq, Nat.cast_sub hBge]; ring
  · have hbeq : (ν % 2 == 0) = false := Bool.eq_false_iff.mpr fun h => he (beq_iff_eq.mp h)
    have hod : Odd ν := Nat.odd_iff.mpr (by omega)
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hod.neg_one_pow]
    unfold n48Val B48R; rw [nat_add_eq, Nat.cast_add]; ring

/-- **Soundness of `checkSincTabQ48Endpoint`**: discharges `SincEndpointCert` and certifies the
    strict sign of `Zeta.hardyZ (pNum / wa.den)` using ONLY pure-`Nat` arithmetic + `wa.Valid`! -/
theorem checkSincTabQ48Endpoint_sound {wa : SincWindowAnchor}
    {pNum uFloor mStart errBound48 : Nat} {sGrid : List CN48} {wantNeg : Bool}
    (hwa : wa.Valid)
    (hGrid : ∀ (j : Nat) (hj : j < sGrid.length),
      ‖cn48Val (sGrid[j]'hj) -
        centeredMainPoly wa.ν (((wa.t0Num : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)) +
          ((mStart + j : Nat) : ℝ) * ((wa.hNum : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)))‖ ≤
        (wa.epsGrid48 : ℝ) / Q48R)
    (hok : checkSincTabQ48Endpoint wa pNum uFloor mStart sGrid errBound48 wantNeg = true) :
    if wantNeg then Zeta.hardyZ ((pNum : ℝ) / (wa.den : ℝ)) < 0
    else 0 < Zeta.hardyZ ((pNum : ℝ) / (wa.den : ℝ)) := by
  unfold checkSincTabQ48Endpoint at hok
  obtain ⟨hG, hok⟩ := (Bool.and_eq_true _ _).mp hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hG
  obtain ⟨⟨⟨⟨hpLoB, hpHiB⟩, hu12B⟩, hmStartEq⟩, hLenS⟩ := hG
  have hpLo : wa.pLoWin ≤ pNum := Nat.le_of_ble_eq_true hpLoB
  have hpHi : pNum ≤ wa.pHiWin := Nat.le_of_ble_eq_true hpHiB
  have hu12 : 12 ≤ uFloor := Nat.le_of_ble_eq_true hu12B
  obtain ⟨ht0B, hok⟩ := (Bool.and_eq_true _ _).mp hok
  have ht0Le : Nat.mul wa.t0Num wa.den ≤ Nat.shiftLeft pNum wa.tShift := Nat.le_of_ble_eq_true ht0B
  obtain ⟨huRng, hok⟩ := (Bool.and_eq_true _ _).mp hok
  simp only [Bool.and_eq_true] at huRng
  have huLoN : uFloor * (wa.hNum * wa.den) ≤ pNum * 2 ^ wa.tShift - wa.t0Num * wa.den := by
    simpa [nat_mul_eq, nat_sub_eq, Nat.shiftLeft_eq] using Nat.le_of_ble_eq_true huRng.1
  have huHiN : pNum * 2 ^ wa.tShift - wa.t0Num * wa.den < (uFloor + 1) * (wa.hNum * wa.den) := by
    simpa [nat_mul_eq, nat_sub_eq, nat_add_eq, Nat.shiftLeft_eq] using Nat.blt_eq.mp huRng.2
  set diff := Nat.sub (Nat.shiftLeft pNum wa.tShift) (Nat.mul wa.t0Num wa.den)
  set hDen := Nat.mul wa.hNum wa.den
  set remU := Nat.sub diff (Nat.mul uFloor hDen)
  set uFrac48 := Nat.div (Nat.shiftLeft remU 48) hDen
  set wGrid := evalWeights26Q48 uFrac48
  set dp := Nat.sub pNum wa.pLoWin
  set rot := cosSinTurns48 (evalTurns96 wa dp)
  set p96 := evalP96 wa dp
  obtain ⟨corrRaw, hcorr, hok⟩ := opt1Bind_true hok
  set tnqN48 := if wa.ν % 2 == 0 then Nat.sub B48 wa.tNegQuarter48 else Nat.add B48 wa.tNegQuarter48
  obtain ⟨hGuards, hok⟩ := (Bool.and_eq_true _ _).mp hok
  simp only [Bool.and_eq_true] at hGuards hok
  obtain ⟨⟨⟨⟨hProdB, hsHatB⟩, hRotB⟩, hCorrB⟩, hCorrRawB⟩ := hGuards
  obtain ⟨hBudB, hEndOk⟩ := hok
  -- Set up `t0R`, `hR`, `tR`, `uR`, `⌊uR⌋ = uFloor`, and `uFrac48` error ≤ `1 / Q48R`
  set t0R : ℝ := (wa.t0Num : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)
  set hR : ℝ := (wa.hNum : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)
  set tR : ℝ := (pNum : ℝ) / (wa.den : ℝ)
  set uR : ℝ := (tR - t0R) / hR
  have hdenR : (0 : ℝ) < (wa.den : ℝ) := Nat.cast_pos.mpr hwa.hdenPos
  have h2sPos : (0 : ℝ) < ((2 ^ wa.tShift : Nat) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0 < 2))
  have hhPos : 0 < hR := div_pos (Nat.cast_pos.mpr hwa.hh1) h2sPos
  have htEq : t0R + uR * hR = tR := by dsimp only [uR]; rw [div_mul_cancel₀ _ hhPos.ne']; ring
  have htLoLe : (wa.pLoWin : ℝ) / (wa.den : ℝ) ≤ tR := div_le_div_of_nonneg_right (Nat.cast_le.mpr hpLo) hdenR.le
  have htHiLe : tR ≤ (wa.pHiWin : ℝ) / (wa.den : ℝ) := div_le_div_of_nonneg_right (Nat.cast_le.mpr hpHi) hdenR.le
  have hhDenPos : 0 < hDen := Nat.mul_pos hwa.hh1 hwa.hdenPos
  have huEqFrac : uR = (diff : ℝ) / (hDen : ℝ) := by
    dsimp only [uR, tR, t0R, hR, diff, hDen]
    have ht0Le' : wa.t0Num * wa.den ≤ pNum * 2 ^ wa.tShift := by
      simpa [Nat.shiftLeft_eq, nat_mul_eq] using ht0Le
    simp only [nat_sub_eq, nat_shiftLeft_mul, nat_mul_eq]
    rw [Nat.cast_sub ht0Le']
    simp only [Nat.cast_mul]
    field_simp [hdenR.ne', h2sPos.ne', (Nat.cast_pos.mpr hwa.hh1).ne']
  have huFloorEq : ⌊uR⌋ = (uFloor : ℤ) := by
    rw [Int.floor_eq_iff, Int.cast_natCast, huEqFrac]
    have h1 : (uFloor : ℝ) * (hDen : ℝ) ≤ (diff : ℝ) := by
      dsimp only [diff, hDen]; simp only [nat_sub_eq, nat_shiftLeft_mul, nat_mul_eq]; exact_mod_cast huLoN
    have h2 : (diff : ℝ) < ((uFloor : ℝ) + 1) * (hDen : ℝ) := by
      dsimp only [diff, hDen]; simp only [nat_sub_eq, nat_shiftLeft_mul, nat_mul_eq]; exact_mod_cast huHiN
    exact ⟨(le_div_iff₀ (Nat.cast_pos.mpr hhDenPos)).mpr h1, (div_lt_iff₀ (Nat.cast_pos.mpr hhDenPos)).mpr h2⟩
  have hremLt : remU < hDen := by
    dsimp only [remU, diff, hDen]; simp only [nat_sub_eq, nat_mul_eq, nat_shiftLeft_mul]
    have hadd : uFloor * (wa.hNum * wa.den) + wa.hNum * wa.den = (uFloor + 1) * (wa.hNum * wa.den) := by ring
    exact Nat.sub_lt_left_of_lt_add huLoN (hadd.symm ▸ huHiN)
  have huFracLt : uFrac48 < Q48 := by
    dsimp only [uFrac48]; rw [nat_shiftLeft_mul]
    have hQ48Eq : 2 ^ 48 = Q48 := by unfold Q48; decide
    have hQ48Pos : 0 < Q48 := by unfold Q48; decide
    exact Nat.div_lt_of_lt_mul (by rw [hQ48Eq]; exact Nat.mul_lt_mul_of_pos_right hremLt hQ48Pos)
  have huFracErr : |(uFrac48 : ℝ) / Q48R - (uR - (⌊uR⌋ : ℝ))| ≤ 1 / Q48R := by
    have hfracEq : uR - (⌊uR⌋ : ℝ) = (remU : ℝ) / (hDen : ℝ) := by
      rw [huFloorEq, Int.cast_natCast, huEqFrac]
      dsimp only [remU]
      have hle : Nat.mul uFloor hDen ≤ diff := by
        dsimp only [diff, hDen]; rw [nat_sub_eq, nat_shiftLeft_mul, nat_mul_eq]; exact huLoN
      rw [nat_sub_eq, Nat.cast_sub hle, nat_mul_eq, Nat.cast_mul]; field_simp [(Nat.cast_pos.mpr hhDenPos).ne']
    rw [hfracEq]
    have hdiv := nat_div_real_sub_le (Nat.shiftLeft remU 48) hDen hhDenPos
    have hsp : (uFrac48 : ℝ) / Q48R - (remU : ℝ) / (hDen : ℝ) =
        (((uFrac48 : Nat) : ℝ) - ((Nat.shiftLeft remU 48 : Nat) : ℝ) / (hDen : ℝ)) / Q48R := by
      rw [nat_shiftLeft_mul, Nat.cast_mul, show ((2 ^ 48 : Nat) : ℝ) = Q48R from rfl]
      field_simp [Q48R_pos.ne', (Nat.cast_pos.mpr hhDenPos).ne']
    rw [hsp, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right hdiv Q48R_pos.le
  -- Discharge `SincEndpointCert` cleanly using `evalWeights26Q48_spec`, `hwa`, `correctionN48_spec`!
  have hLenW : wGrid.length = 26 := evalWeights26Q48_len uFrac48
  have hIdxEq : ∀ j : Nat, ((mStart + j : Nat) : ℝ) = (stencilIdx 13 uR j : ℝ) := by
    intro j; simp only [stencilIdx, huFloorEq]
    have : (mStart + j : ℤ) = (uFloor : ℤ) - 13 + 1 + (j : ℤ) := by
      rw [hmStartEq, nat_sub_eq, nat_add_eq]; omega
    exact_mod_cast this
  have hWAcc := evalWeights26Q48_spec huFracLt huFracErr
  have hStats := sumNormStats48_spec sGrid wGrid 0 0 0 (by rw [hLenS, hLenW])
  simp only [Nat.cast_zero, zero_div, zero_add] at hStats
  -- Correction error bound via `correctionN48_spec` + `n48Mul_approx` + `hwa.hTnq`
  have hpRng : 0 ≤ Real.sqrt (tR / (2 * Real.pi)) - (wa.ν : ℝ) ∧
      Real.sqrt (tR / (2 * Real.pi)) - (wa.ν : ℝ) ≤ 1 := by
    have hfl := hwa.hFloor tR htLoLe htHiLe
    rw [← hfl]
    exact ⟨sub_nonneg.mpr (Nat.floor_le (Real.sqrt_nonneg _)),
      by linarith [Nat.lt_floor_add_one (Real.sqrt (tR / (2 * Real.pi)))]⟩
  have hcorrRawSpec := correctionN48_spec hpRng.1 hpRng.2 (hwa.hP96 pNum hpLo hpHi) hcorr
  have htnqVal : n48Val tnqN48 = -((-1 : ℝ) ^ wa.ν) * ((wa.tNegQuarter48 : ℝ) / Q48R) :=
    n48Val_signedTnq hwa.hTnqLe
  have htnqLe1 : |n48Val tnqN48| ≤ 1 := by
    rw [htnqVal, abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le), div_le_one Q48R_pos]
    exact_mod_cast hwa.hTnqLe
  have hcorrRawBd : |n48Val corrRaw| ≤ 100 := by
    rw [n48Abs48_val, div_le_iff₀ Q48R_pos]
    have h := Nat.le_of_ble_eq_true hCorrRawB
    have : (n48Abs48 corrRaw : ℝ) ≤ (Nat.mul 100 Q48 : Nat) := Nat.cast_le.mpr h
    simpa [nat_mul_eq, Q48R] using this
  have hmulCorr : |n48Val (n48Mul tnqN48 corrRaw) -
      (-((-1 : ℝ) ^ wa.ν) * ((wa.tNegQuarter48 : ℝ) / Q48R)) * n48Val corrRaw| ≤ 1 / Q48R := by
    have hm := n48Mul_approx (n48Mul_noUnder_of_abs (x := tnqN48) (y := corrRaw)
      (by nlinarith only [htnqLe1, hcorrRawBd, abs_nonneg (n48Val tnqN48), abs_nonneg (n48Val corrRaw)]))
    rwa [htnqVal] at hm
  set pR : ℝ := Real.sqrt (tR / (2 * Real.pi)) - (wa.ν : ℝ)
  have hcorrErr : |n48Val (n48Mul tnqN48 corrRaw) - rsCorrTerm wa.ν tR| ≤
      ((Nat.add (Nat.add
        (Nat.add (Nat.shiftRight (Nat.mul wa.tNegQuarter48 (1 <<< 28)) 48) 2)
        (Nat.add (Nat.shiftRight (Nat.mul (Nat.add (n48Abs48 corrRaw) (1 <<< 28)) wa.tNegQuarterErr48) 48) 2))
        1 : Nat) : ℝ) / Q48R := by
    have hrsEq : rsCorrTerm wa.ν tR = (-((-1 : ℝ) ^ wa.ν)) * (tR / (2 * Real.pi)) ^ (-(1 / 4 : ℝ)) * correction pR := by
      unfold rsCorrTerm; dsimp only [pR]; ring
    rw [hrsEq]
    have hsp : n48Val (n48Mul tnqN48 corrRaw) - (-((-1 : ℝ) ^ wa.ν)) * (tR / (2 * Real.pi)) ^ (-(1 / 4 : ℝ)) * correction pR =
        (n48Val (n48Mul tnqN48 corrRaw) - (-((-1 : ℝ) ^ wa.ν) * ((wa.tNegQuarter48 : ℝ) / Q48R)) * n48Val corrRaw) +
        (-((-1 : ℝ) ^ wa.ν)) * (((wa.tNegQuarter48 : ℝ) / Q48R) * (n48Val corrRaw - correction pR)) +
        (-((-1 : ℝ) ^ wa.ν)) * (((wa.tNegQuarter48 : ℝ) / Q48R - (tR / (2 * Real.pi)) ^ (-(1 / 4 : ℝ))) * correction pR) := by ring
    rw [hsp]
    have htri := (abs_add_le
      ((n48Val (n48Mul tnqN48 corrRaw) - (-((-1 : ℝ) ^ wa.ν) * ((wa.tNegQuarter48 : ℝ) / Q48R)) * n48Val corrRaw) +
       (-((-1 : ℝ) ^ wa.ν)) * (((wa.tNegQuarter48 : ℝ) / Q48R) * (n48Val corrRaw - correction pR)))
      ((-((-1 : ℝ) ^ wa.ν)) * (((wa.tNegQuarter48 : ℝ) / Q48R - (tR / (2 * Real.pi)) ^ (-(1 / 4 : ℝ))) * correction pR))).trans
      (add_le_add (abs_add_le
        (n48Val (n48Mul tnqN48 corrRaw) - (-((-1 : ℝ) ^ wa.ν) * ((wa.tNegQuarter48 : ℝ) / Q48R)) * n48Val corrRaw)
        ((-((-1 : ℝ) ^ wa.ν)) * (((wa.tNegQuarter48 : ℝ) / Q48R) * (n48Val corrRaw - correction pR)))) le_rfl)
    have hsgn : |-((-1 : ℝ) ^ wa.ν)| = 1 := by rw [abs_neg, abs_pow, abs_neg, abs_one, one_pow]
    simp only [abs_mul, hsgn, one_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le)] at htri
    have hcpAbs : |correction pR| ≤ ((Nat.add (n48Abs48 corrRaw) (1 <<< 28) : Nat) : ℝ) / Q48R := by
      have h1 := abs_sub_abs_le_abs_sub (correction pR) (n48Val corrRaw)
      rw [abs_sub_comm] at hcorrRawSpec
      rw [n48Abs48_val] at h1
      have h2 : ((Nat.add (n48Abs48 corrRaw) (1 <<< 28) : Nat) : ℝ) / Q48R =
          (n48Abs48 corrRaw : ℝ) / Q48R + ((2 ^ 28 : Nat) : ℝ) / Q48R := by
        rw [nat_add_eq, Nat.cast_add, add_div]; norm_num
      linarith
    have hm1 : ((wa.tNegQuarter48 : ℝ) / Q48R) * |n48Val corrRaw - correction pR| ≤
        ((Nat.add (Nat.shiftRight (Nat.mul wa.tNegQuarter48 (1 <<< 28)) 48) 2 : Nat) : ℝ) / Q48R := by
      have ha := mul_le_mul_of_nonneg_left hcorrRawSpec (div_nonneg (Nat.cast_nonneg wa.tNegQuarter48) Q48R_pos.le)
      have hb : ((wa.tNegQuarter48 : ℝ) / Q48R) * (((2 ^ 28 : Nat) : ℝ) / Q48R) ≤
          ((Nat.add (Nat.shiftRight (Nat.mul wa.tNegQuarter48 (1 <<< 28)) 48) 2 : Nat) : ℝ) / Q48R := by
        convert q48_mul_shift_le wa.tNegQuarter48 (1 <<< 28) using 3
      exact ha.trans hb
    have hm2 : |(wa.tNegQuarter48 : ℝ) / Q48R - (tR / (2 * Real.pi)) ^ (-(1 / 4 : ℝ))| * |correction pR| ≤
        ((Nat.add (Nat.shiftRight (Nat.mul (Nat.add (n48Abs48 corrRaw) (1 <<< 28)) wa.tNegQuarterErr48) 48) 2 : Nat) : ℝ) / Q48R := by
      have ha := mul_le_mul (hwa.hTnq tR htLoLe htHiLe) hcpAbs (abs_nonneg _)
        (div_nonneg (Nat.cast_nonneg wa.tNegQuarterErr48) Q48R_pos.le)
      rw [mul_comm ((wa.tNegQuarterErr48 : ℝ) / Q48R)] at ha
      exact ha.trans (q48_mul_shift_le (Nat.add (n48Abs48 corrRaw) (1 <<< 28)) wa.tNegQuarterErr48)
    set e1 := Nat.add (Nat.shiftRight (Nat.mul wa.tNegQuarter48 (1 <<< 28)) 48) 2
    set e2 := Nat.add (Nat.shiftRight (Nat.mul (Nat.add (n48Abs48 corrRaw) (1 <<< 28)) wa.tNegQuarterErr48) 48) 2
    have hesp : ((Nat.add (Nat.add e1 e2) 1 : Nat) : ℝ) / Q48R = (e1 : ℝ) / Q48R + (e2 : ℝ) / Q48R + 1 / Q48R := by
      simp only [nat_add_eq, Nat.cast_add, Nat.cast_one, add_div]
    linarith only [htri, hmulCorr, hm1, hm2, hesp]
  -- Assemble `SincEndpointCert` and conclude via `checkSincEndpoint48_sound`!
  set stats := sumNormStats48 sGrid wGrid 0 0 0
  have hProdBd : listProdNorm sGrid wGrid + ((2 * 13 : Nat) : ℝ) / Q48R ≤ 2000 := by
    rw [listProdNorm_eq_sum sGrid wGrid (by rw [hLenS, hLenW])]
    have hle := Nat.le_of_ble_eq_true hProdB
    have hleR : ((Nat.add stats.2.2 26 : Nat) : ℝ) / Q48R ≤ 2000 := by
      rw [div_le_iff₀ Q48R_pos]; have : (Nat.add stats.2.2 26 : ℝ) ≤ (Nat.mul 2000 Q48 : Nat) := Nat.cast_le.mpr hle
      simpa [nat_mul_eq, Q48R] using this
    simp only [nat_add_eq, Nat.cast_add, add_div] at hleR
    have h26 : ((2 * 13 : Nat) : ℝ) = ((26 : Nat) : ℝ) := by norm_num
    rw [h26]; linarith only [hStats.2.2, hleR]
  have hsHatBd : ‖cn48Val (evalSincSum48 sGrid wGrid)‖ ≤ 1000 := by
    have hle := Nat.le_of_ble_eq_true hsHatB
    have hleR : ((Nat.add (n48Abs48 (evalSincSum48 sGrid wGrid).re) (n48Abs48 (evalSincSum48 sGrid wGrid).im) : Nat) : ℝ) / Q48R ≤ 1000 := by
      rw [div_le_iff₀ Q48R_pos]
      have : ((Nat.add (n48Abs48 (evalSincSum48 sGrid wGrid).re) (n48Abs48 (evalSincSum48 sGrid wGrid).im) : Nat) : ℝ) ≤ (Nat.mul 1000 Q48 : Nat) := Nat.cast_le.mpr hle
      simpa [nat_mul_eq, Q48R] using this
    exact (cn48_norm_le_abs48 _).trans hleR
  have hRotAcc := hwa.hRot pNum hpLo hpHi
  have hRotNorm : ‖cn48Val rot‖ ≤ 1.05 := by
    have hle := Nat.le_of_ble_eq_true hRotB
    have hleR : ((wa.phiErr48 + 137 : Nat) : ℝ) / Q48R ≤ 1 / 20 := by
      have h20 : (wa.phiErr48 + 137) * 20 ≤ Q48 :=
        le_trans (Nat.mul_le_mul_right 20 hle) (Nat.div_mul_le_self Q48 20)
      have h20R : ((wa.phiErr48 + 137 : Nat) : ℝ) * 20 ≤ Q48R := by
        have := Nat.cast_le (α := ℝ).mpr h20
        rwa [Nat.cast_mul, Nat.cast_ofNat] at this
      rw [div_le_iff₀ Q48R_pos, show (1 / 20 : ℝ) * Q48R = Q48R / 20 by ring,
        le_div_iff₀ (by norm_num : (0 : ℝ) < 20)]
      exact h20R
    have htri := norm_add_le (expI (sincTargetPhase wa.ν tR)) (cn48Val rot - expI (sincTargetPhase wa.ν tR))
    rw [add_sub_cancel, norm_expI] at htri
    have h105 : (1 : ℝ) + 1 / 20 = 1.05 := by norm_num
    linarith only [htri, hRotAcc, hleR, h105]
  have hCorrNorm : |n48Val (n48Mul tnqN48 corrRaw)| ≤ 10 := by
    rw [n48Abs48_val, div_le_iff₀ Q48R_pos]
    have h := Nat.le_of_ble_eq_true hCorrB
    have : (n48Abs48 (n48Mul tnqN48 corrRaw) : ℝ) ≤ (Nat.mul 10 Q48 : Nat) := Nat.cast_le.mpr h
    simpa [nat_mul_eq, Q48R] using this
  have hSumPhi : ∑ k ∈ stencilSet 13 uR, |gaussSinc (212 / 100) (uR - (k : ℝ))| ≤
      ((Nat.add stats.2.1 (Nat.mul 26 EPS_WEIGHT_TAB48) : Nat) : ℝ) / Q48R := by
    have hbij : ∑ k ∈ stencilSet 13 uR, |gaussSinc (212 / 100) (uR - (k : ℝ))| =
        ∑ j : Fin 26, |gaussSinc (212 / 100) (uR - (stencilIdx 13 uR j.1 : ℝ))| := by
      symm
      refine Finset.sum_nbij (fun j : Fin 26 => stencilIdx 13 uR j.1) ?_ ?_ ?_ ?_
      · intro j _; simp only [stencilSet, stencilIdx, Finset.mem_Icc]; omega
      · intro a _ b _ h; simp only [stencilIdx] at h; exact Fin.ext (by omega)
      · intro k hk; simp only [Finset.mem_coe, stencilSet, Finset.mem_Icc] at hk
        refine ⟨⟨(k - (⌊uR⌋ - 13 + 1)).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
        simp only [stencilIdx]; omega
      · intro _ _; rfl
    rw [hbij]
    have hle : ∑ j : Fin 26, |gaussSinc (212 / 100) (uR - (stencilIdx 13 uR j.1 : ℝ))| ≤
        ∑ j : Fin 26, (|n48Val (wGrid[j.1]'(hLenW.symm ▸ j.2))| + (EPS_WEIGHT_TAB48 : ℝ) / Q48R) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 := abs_sub_abs_le_abs_sub (gaussSinc (212 / 100) (uR - (stencilIdx 13 uR j.1 : ℝ)))
        (n48Val (wGrid[j.1]'(hLenW.symm ▸ j.2)))
      have h2 := hWAcc j.1 j.2; rw [abs_sub_comm] at h2; linarith
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hle
    have hrewW : ∑ j : Fin 26, |n48Val (wGrid[j.1]'(hLenW.symm ▸ j.2))| =
        ∑ j : Fin wGrid.length, |n48Val (wGrid[j.1]'j.2)| :=
      Finset.sum_nbij (fun j : Fin 26 => ⟨j.1, hLenW.symm ▸ j.2⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, hLenW ▸ j.2⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
    rw [hrewW] at hle
    have hsplit : ((Nat.add stats.2.1 (Nat.mul 26 EPS_WEIGHT_TAB48) : Nat) : ℝ) / Q48R =
        (stats.2.1 : ℝ) / Q48R + 26 * ((EPS_WEIGHT_TAB48 : ℝ) / Q48R) := by
      rw [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div, mul_div_assoc]
    linarith [hStats.2.1]
  have hSumS : ∑ j : Fin (2 * 13), ‖cn48Val (sGrid[j.1]'(hLenS.symm ▸ j.2))‖ ≤ (stats.1 : ℝ) / Q48R := by
    have hrewS : ∑ j : Fin (2 * 13), ‖cn48Val (sGrid[j.1]'(hLenS.symm ▸ j.2))‖ =
        ∑ j : Fin sGrid.length, ‖cn48Val (sGrid[j.1]'j.2)‖ :=
      Finset.sum_nbij (fun j : Fin (2 * 13) => ⟨j.1, hLenS.symm ▸ j.2⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, by change j.1 < 26; rw [← hLenS]; exact j.2⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
    rw [hrewS]; exact hStats.1
  have hTrunc : 2 * Real.sqrt (wa.ν : ℝ) * (sincAliasErr (212 / 100) (45 / 100) + sincTruncErr 13 (212 / 100)) < 111 / 10000000 :=
    SincTier.t26.trunc_lt hwa.hνMax
  have hRem :
      2 * ((wa.epsGrid48 : ℝ) / Q48R) * (∑ k ∈ stencilSet 13 uR, |gaussSinc (212 / 100) (uR - (k : ℝ))|) +
      (2 * (((EPS_WEIGHT_TAB48 : ℝ) / Q48R) * (∑ j : Fin (2 * 13), ‖cn48Val (sGrid[j.1]'(hLenS.symm ▸ j.2))‖) +
        (4 * (13 : ℝ)) / Q48R) + 4 / Q48R) +
      2 * (111 / 10000000 : ℝ) +
      2 * (((wa.phiErr48 + 137 : Nat) : ℝ) / Q48R) * ‖cn48Val (evalSincSum48 sGrid wGrid)‖ +
      (((Nat.add (Nat.add
        (Nat.add (Nat.shiftRight (Nat.mul wa.tNegQuarter48 (1 <<< 28)) 48) 2)
        (Nat.add (Nat.shiftRight (Nat.mul (Nat.add (n48Abs48 corrRaw) (1 <<< 28)) wa.tNegQuarterErr48) 48) 2))
        1 : Nat) : ℝ) / Q48R + hardyZErrorBoundRS₀ tR) ≤ (errBound48 : ℝ) / Q48R := by
    have h1 : 2 * ((wa.epsGrid48 : ℝ) / Q48R) * (∑ k ∈ stencilSet 13 uR, |gaussSinc (212 / 100) (uR - (k : ℝ))|) ≤
        ((Nat.add (Nat.shiftRight (Nat.mul (Nat.mul 2 wa.epsGrid48) (Nat.add stats.2.1 (Nat.mul 26 EPS_WEIGHT_TAB48))) 48) 2 : Nat) : ℝ) / Q48R :=
      (mul_le_mul_of_nonneg_left hSumPhi (by positivity)).trans
        (q48_two_mul_shift_le wa.epsGrid48 (Nat.add stats.2.1 (Nat.mul 26 EPS_WEIGHT_TAB48)))
    have h2 : 2 * (((EPS_WEIGHT_TAB48 : ℝ) / Q48R) * (∑ j : Fin (2 * 13), ‖cn48Val (sGrid[j.1]'(hLenS.symm ▸ j.2))‖) +
          (4 * (13 : ℝ)) / Q48R) + 4 / Q48R ≤
        ((Nat.add (Nat.shiftRight (Nat.mul (Nat.mul 2 EPS_WEIGHT_TAB48) stats.1) 48) 110 : Nat) : ℝ) / Q48R := by
      have ha := (mul_le_mul_of_nonneg_left hSumS (show (0 : ℝ) ≤ 2 * ((EPS_WEIGHT_TAB48 : ℝ) / Q48R) by positivity)).trans
        (q48_two_mul_shift_le EPS_WEIGHT_TAB48 stats.1)
      have h110 : ((Nat.add (Nat.shiftRight (Nat.mul (Nat.mul 2 EPS_WEIGHT_TAB48) stats.1) 48) 110 : Nat) : ℝ) / Q48R =
          ((Nat.add (Nat.shiftRight (Nat.mul (Nat.mul 2 EPS_WEIGHT_TAB48) stats.1) 48) 2 : Nat) : ℝ) / Q48R + 108 / Q48R := by
        simp only [nat_add_eq, Nat.cast_add, Nat.cast_ofNat, add_div]; ring
      have halg : 2 * (((EPS_WEIGHT_TAB48 : ℝ) / Q48R) * (∑ j : Fin (2 * 13), ‖cn48Val (sGrid[j.1]'(hLenS.symm ▸ j.2))‖) +
            (4 * (13 : ℝ)) / Q48R) + 4 / Q48R =
          2 * ((EPS_WEIGHT_TAB48 : ℝ) / Q48R) * (∑ j : Fin (2 * 13), ‖cn48Val (sGrid[j.1]'(hLenS.symm ▸ j.2))‖) + 108 / Q48R := by ring
      linarith only [ha, h110, halg]
    have h3 : 2 * (111 / 10000000 : ℝ) ≤ ((Nat.add (Nat.div (Nat.mul 222 Q48) 10000000) 2 : Nat) : ℝ) / Q48R := by
      have hlt := Nat.lt_div_mul_add (a := Nat.mul 222 Q48) (by decide : 0 < 10000000)
      have hnat : Nat.mul 222 Q48 ≤ (Nat.div (Nat.mul 222 Q48) 10000000 + 2) * 10000000 := by
        rw [Nat.add_mul]
        exact le_trans hlt.le (Nat.add_le_add_left (by decide : 10000000 ≤ 2 * 10000000) _)
      have hleR : (222 : ℝ) * Q48R ≤ ((Nat.add (Nat.div (Nat.mul 222 Q48) 10000000) 2 : Nat) : ℝ) * 10000000 := by
        have := Nat.cast_le (α := ℝ).mpr hnat
        simpa only [nat_mul_eq, nat_add_eq, Nat.cast_mul, Nat.cast_ofNat, show (Q48 : ℝ) = Q48R from rfl] using this
      calc 2 * (111 / 10000000 : ℝ) = 222 / 10000000 := by norm_num
        _ ≤ ((Nat.add (Nat.div (Nat.mul 222 Q48) 10000000) 2 : Nat) : ℝ) / Q48R := by
          rw [div_le_div_iff₀ (by norm_num) Q48R_pos]; exact hleR
    have h4 : 2 * (((wa.phiErr48 + 137 : Nat) : ℝ) / Q48R) * ‖cn48Val (evalSincSum48 sGrid wGrid)‖ ≤
        ((Nat.add (Nat.shiftRight (Nat.mul (Nat.mul 2 (Nat.add wa.phiErr48 137))
          (Nat.add (n48Abs48 (evalSincSum48 sGrid wGrid).re) (n48Abs48 (evalSincSum48 sGrid wGrid).im))) 48) 2 : Nat) : ℝ) / Q48R :=
      (mul_le_mul_of_nonneg_left (cn48_norm_le_abs48 (evalSincSum48 sGrid wGrid))
        (show (0 : ℝ) ≤ 2 * (((wa.phiErr48 + 137 : Nat) : ℝ) / Q48R) by positivity)).trans
        (q48_two_mul_shift_le (Nat.add wa.phiErr48 137)
          (Nat.add (n48Abs48 (evalSincSum48 sGrid wGrid).re) (n48Abs48 (evalSincSum48 sGrid wGrid).im)))
    have h5 := hwa.hErrRS0 tR htLoLe htHiLe
    set tGridN := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul 2 wa.epsGrid48) (Nat.add stats.2.1 (Nat.mul 26 EPS_WEIGHT_TAB48))) 48) 2
    set tWeightN := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul 2 EPS_WEIGHT_TAB48) stats.1) 48) 110
    set tTruncN := Nat.add (Nat.div (Nat.mul 222 Q48) 10000000) 2
    set tRotN := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul 2 (Nat.add wa.phiErr48 137))
      (Nat.add (n48Abs48 (evalSincSum48 sGrid wGrid).re) (n48Abs48 (evalSincSum48 sGrid wGrid).im))) 48) 2
    set epsCorrN := Nat.add (Nat.add
      (Nat.add (Nat.shiftRight (Nat.mul wa.tNegQuarter48 (1 <<< 28)) 48) 2)
      (Nat.add (Nat.shiftRight (Nat.mul (Nat.add (n48Abs48 corrRaw) (1 <<< 28)) wa.tNegQuarterErr48) 48) 2)) 1
    have hBudR : ((Nat.add (Nat.add (Nat.add (Nat.add tGridN tWeightN) tTruncN) tRotN)
        (Nat.add epsCorrN wa.errRS0_48) : Nat) : ℝ) / Q48R ≤ (errBound48 : ℝ) / Q48R :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_ble_eq_true hBudB)) Q48R_pos.le
    have hBudSp : ((Nat.add (Nat.add (Nat.add (Nat.add tGridN tWeightN) tTruncN) tRotN)
        (Nat.add epsCorrN wa.errRS0_48) : Nat) : ℝ) / Q48R =
        (tGridN : ℝ) / Q48R + (tWeightN : ℝ) / Q48R + (tTruncN : ℝ) / Q48R +
        (tRotN : ℝ) / Q48R + (epsCorrN : ℝ) / Q48R + (wa.errRS0_48 : ℝ) / Q48R := by
      simp only [nat_add_eq, Nat.cast_add, add_div]; ring
    linarith only [h1, h2, h3, h4, h5, hBudR, hBudSp]
  have hCert : SincEndpointCert wa.ν 13 (212 / 100) hR (45 / 100) t0R uR sGrid wGrid rot
      (n48Mul tnqN48 corrRaw) errBound48 := {
    hν := hwa.hν1
    hRs := by decide
    hLenS := hLenS
    hLenW := hLenW
    hσ := by norm_num
    hh := hhPos
    hg := by norm_num
    hNyq := hwa.hNyq
    hT16 := by rw [htEq]; exact hwa.hT16 tR htLoLe htHiLe
    hFloor := by rw [htEq]; exact hwa.hFloor tR htLoLe htHiLe
    hProdBd := hProdBd
    hsHatBd := hsHatBd
    hRotNorm := hRotNorm
    hCorrNorm := hCorrNorm
    epsGrid := (wa.epsGrid48 : ℝ) / Q48R
    epsWeight := (EPS_WEIGHT_TAB48 : ℝ) / Q48R
    epsRot := ((wa.phiErr48 + 137 : Nat) : ℝ) / Q48R
    epsCorr := ((Nat.add (Nat.add
        (Nat.add (Nat.shiftRight (Nat.mul wa.tNegQuarter48 (1 <<< 28)) 48) 2)
        (Nat.add (Nat.shiftRight (Nat.mul (Nat.add (n48Abs48 corrRaw) (1 <<< 28)) wa.tNegQuarterErr48) 48) 2))
        1 : Nat) : ℝ) / Q48R
    hEpsGridNN := div_nonneg (Nat.cast_nonneg _) Q48R_pos.le
    hEpsWeightNN := div_nonneg (Nat.cast_nonneg _) Q48R_pos.le
    hEpsRotNN := div_nonneg (Nat.cast_nonneg _) Q48R_pos.le
    hEpsCorrNN := div_nonneg (Nat.cast_nonneg _) Q48R_pos.le
    hGridAcc := fun j hj => by rw [← hIdxEq j]; exact hGrid j (hLenS.symm ▸ hj)
    hWeightAcc := fun j hj => hWAcc j hj
    hRotAcc := by rw [htEq]; exact hRotAcc
    hCorrAcc := by rw [htEq]; exact hcorrErr
    hBudget := budget_of_truncCap hLenS hTrunc (by rw [htEq]; exact hRem)
  }
  have hs := checkSincEndpoint48_sound hCert hEndOk
  rwa [htEq] at hs

/-- **Soundness of `checkSincTabQ48Bracket`**: yields a genuine critical-line zero inside
    `(b.pLo / wa.den, b.pHi / wa.den)` using ONLY pure-`Nat` TabQ48 verification! -/
theorem checkSincTabQ48Bracket_zero {wa : SincWindowAnchor} {b : SincTabBracket}
    (hwa : wa.Valid)
    (hGridLo : ∀ (j : Nat) (hj : j < b.sGridLo.length),
      ‖cn48Val (b.sGridLo[j]'hj) -
        centeredMainPoly wa.ν (((wa.t0Num : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)) +
          ((b.mStartLo + j : Nat) : ℝ) * ((wa.hNum : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)))‖ ≤
        (wa.epsGrid48 : ℝ) / Q48R)
    (hGridHi : ∀ (j : Nat) (hj : j < b.sGridHi.length),
      ‖cn48Val (b.sGridHi[j]'hj) -
        centeredMainPoly wa.ν (((wa.t0Num : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)) +
          ((b.mStartHi + j : Nat) : ℝ) * ((wa.hNum : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)))‖ ≤
        (wa.epsGrid48 : ℝ) / Q48R)
    (hok : checkSincTabQ48Bracket wa b = true) :
    ∃ t ∈ Set.Ioo ((b.pLo : ℝ) / (wa.den : ℝ)) ((b.pHi : ℝ) / (wa.den : ℝ)),
      riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by
  unfold checkSincTabQ48Bracket at hok
  simp only [Bool.and_eq_true] at hok
  have hleN : b.pLo ≤ b.pHi := Nat.le_of_ble_eq_true hok.1.1
  have hSignLo := checkSincTabQ48Endpoint_sound hwa hGridLo hok.1.2
  have hSignHi := checkSincTabQ48Endpoint_sound hwa hGridHi hok.2
  have hdenR : (0 : ℝ) < (wa.den : ℝ) := Nat.cast_pos.mpr hwa.hdenPos
  have hle : (b.pLo : ℝ) / (wa.den : ℝ) ≤ (b.pHi : ℝ) / (wa.den : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hleN) hdenR.le
  -- `b.pLo / wa.den > 0` from `wa.pLoWin ≤ b.pLo` and `hwa.hT16`
  have hpLoWin : wa.pLoWin ≤ b.pLo := by
    have h1 := hok.1.2
    unfold checkSincTabQ48Endpoint at h1
    obtain ⟨hG, _⟩ := (Bool.and_eq_true _ _).mp h1
    simp only [Bool.and_eq_true] at hG
    exact Nat.le_of_ble_eq_true hG.1.1.1.1
  have hloPos : 0 < (b.pLo : ℝ) / (wa.den : ℝ) := by
    have h16 := hwa.hT16 ((wa.pLoWin : ℝ) / (wa.den : ℝ)) le_rfl
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hwa.hWinOrd) hdenR.le)
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hposW : 0 < (wa.pLoWin : ℝ) / (wa.den : ℝ) := by linarith [(le_div_iff₀ h2pi).mp h16]
    exact lt_of_lt_of_le hposW (div_le_div_of_nonneg_right (Nat.cast_le.mpr hpLoWin) hdenR.le)
  have hprod : Zeta.hardyZ ((b.pLo : ℝ) / (wa.den : ℝ)) * Zeta.hardyZ ((b.pHi : ℝ) / (wa.den : ℝ)) < 0 := by
    cases h : b.initNeg <;> simp [h] at hSignLo hSignHi
    · exact mul_neg_of_pos_of_neg hSignLo hSignHi
    · exact mul_neg_of_neg_of_pos hSignLo hSignHi
  have hcont : ContinuousOn Zeta.hardyZ (Set.Icc ((b.pLo : ℝ) / (wa.den : ℝ)) ((b.pHi : ℝ) / (wa.den : ℝ))) :=
    continuousOn_hardyZ.mono fun x hx => hloPos.le.trans hx.1
  obtain ⟨t, ht, hzero⟩ : ∃ t ∈ Set.Icc ((b.pLo : ℝ) / (wa.den : ℝ)) ((b.pHi : ℝ) / (wa.den : ℝ)),
      Zeta.hardyZ t = 0 := by
    rcases mul_neg_iff.mp hprod with ⟨hp, hn⟩ | ⟨hn, hp⟩
    · exact intermediate_value_Icc' hle hcont ⟨hn.le, hp.le⟩
    · exact intermediate_value_Icc hle hcont ⟨hn.le, hp.le⟩
  have hne := ne_of_lt hprod
  have htIoo : t ∈ Set.Ioo ((b.pLo : ℝ) / (wa.den : ℝ)) ((b.pHi : ℝ) / (wa.den : ℝ)) :=
    ⟨lt_of_le_of_ne ht.1 (fun heq => left_ne_zero_of_mul hne (heq ▸ hzero)),
     lt_of_le_of_ne ht.2 (fun heq => right_ne_zero_of_mul hne (heq ▸ hzero))⟩
  exact ⟨t, htIoo, (hardyZ_eq_zero_iff_riemannZeta (hloPos.le.trans htIoo.1.le)).mp hzero⟩

end TabSincSound

/-! ### 6. Zero-Sinc Touching-Grid Nudge Eliminator & Top-Window Glue Theorem -/

section TouchNudgeAndGlue

/-- Elementary Lipschitz bound on `centeredMainPoly ν t`:
    `‖centeredMainPoly ν t' - centeredMainPoly ν t‖ ≤ √ν · log ν · |t' - t|` (for `ν ≥ 1`). -/
theorem centeredMainPoly_lip {ν : ℕ} (hν : 1 ≤ ν) (t t' : ℝ) :
    ‖centeredMainPoly ν t' - centeredMainPoly ν t‖ ≤
      Real.sqrt (ν : ℝ) * Real.log (ν : ℝ) * |t' - t| := by
  unfold centeredMainPoly
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hlogNN : 0 ≤ Real.log (ν : ℝ) := Real.log_nonneg (by exact_mod_cast hν)
  have hterm : ∀ n ∈ Finset.Icc 1 ν,
      ‖((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
          Complex.exp (I * (((Real.log (ν : ℝ) / 2 - Real.log (n : ℝ) : ℝ) : ℂ)) * (t' : ℂ)) -
        ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
          Complex.exp (I * (((Real.log (ν : ℝ) / 2 - Real.log (n : ℝ) : ℝ) : ℂ)) * (t : ℂ))‖ ≤
        (1 / Real.sqrt (n : ℝ)) * (Real.log (ν : ℝ) / 2 * |t' - t|) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have heq : Complex.exp (I * (((Real.log (ν : ℝ) / 2 - Real.log (n : ℝ) : ℝ) : ℂ)) * (t' : ℂ)) -
        Complex.exp (I * (((Real.log (ν : ℝ) / 2 - Real.log (n : ℝ) : ℝ) : ℂ)) * (t : ℂ)) =
        expI ((Real.log (ν : ℝ) / 2 - Real.log (n : ℝ)) * t') -
        expI ((Real.log (ν : ℝ) / 2 - Real.log (n : ℝ)) * t) := by
      unfold expI; congr 2 <;> push_cast <;> ring
    rw [heq]
    refine (expI_sub_norm_le_abs _ _).trans ?_
    rw [show (Real.log (ν : ℝ) / 2 - Real.log (n : ℝ)) * t' - (Real.log (ν : ℝ) / 2 - Real.log (n : ℝ)) * t =
        (Real.log (ν : ℝ) / 2 - Real.log (n : ℝ)) * (t' - t) by ring, abs_mul]
    have hlogn0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn.1)
    have hlognLe : Real.log (n : ℝ) ≤ Real.log (ν : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hn.2)
    have habs : |Real.log (ν : ℝ) / 2 - Real.log (n : ℝ)| ≤ Real.log (ν : ℝ) / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)
  calc _ ≤ ∑ n ∈ Finset.Icc 1 ν, (1 / Real.sqrt (n : ℝ)) * (Real.log (ν : ℝ) / 2 * |t' - t|) :=
        Finset.sum_le_sum hterm
    _ = (∑ n ∈ Finset.Icc 1 ν, (1 / Real.sqrt (n : ℝ))) * (Real.log (ν : ℝ) / 2 * |t' - t|) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (2 * Real.sqrt (ν : ℝ)) * (Real.log (ν : ℝ) / 2 * |t' - t|) :=
        mul_le_mul_of_nonneg_right (sum_inv_sqrt_le_two_sqrt ν) (by positivity)
    _ = Real.sqrt (ν : ℝ) * Real.log (ν : ℝ) * |t' - t| := by ring

/-- Zero-sinc touching-grid nudge certificate: resolves a touching grid bracket `(mLo, mHi)`
    (nudging `mLo` by `dUlpLo` ULPs of `1/den`, e.g. `1`, and `mHi` by `dUlpHi = 0`) using ONLY
    1 grid sample per endpoint (`< 0.1 ms`!) and ZERO sinc stencils/interpolations! -/
structure TouchNudgeBracket where
  mLo : Nat
  mHi : Nat
  pLo : Nat
  pHi : Nat
  dUlpLo : Nat
  dUlpHi : Nat
  sLo : CN48
  sHi : CN48
  errBound48 : Nat
  initNeg : Bool

/-- Pure-`Nat` single-sample Lipschitz-nudged sign verifier (`ZERO` sinc sum!). -/
def checkTouchNudgeEndpoint (wa : SincWindowAnchor) (m pNum dUlp : Nat)
    (sVal : CN48) (errBound48 : Nat) (wantNeg : Bool) : Bool :=
  (Nat.ble wa.pLoWin pNum && Nat.ble pNum wa.pHiWin) &&
  let lhs := Nat.shiftLeft pNum wa.tShift
  let rhs := Nat.mul (Nat.add wa.t0Num (Nat.mul m wa.hNum)) wa.den
  let absDiff := if Nat.ble rhs lhs then Nat.sub lhs rhs else Nat.sub rhs lhs
  Nat.ble absDiff (Nat.shiftLeft dUlp wa.tShift) &&
  let dp := Nat.sub pNum wa.pLoWin
  let rot := cosSinTurns48 (evalTurns96 wa dp)
  let p96 := evalP96 wa dp
  opt1Bind (correctionN48 p96) fun corrRaw =>
    let tnqN48 := if wa.ν % 2 == 0 then Nat.sub B48 wa.tNegQuarter48 else Nat.add B48 wa.tNegQuarter48
    let corrTerm := n48Mul tnqN48 corrRaw
    let corrAbs48 := n48Abs48 corrTerm
    let corrRawAbs48 := n48Abs48 corrRaw
    let sAbs48 := Nat.add (n48Abs48 sVal.re) (n48Abs48 sVal.im)
    let rotErr48 := Nat.add wa.phiErr48 137
    (Nat.ble sAbs48 (Nat.mul 1000 Q48) &&
     Nat.ble rotErr48 (Nat.div Q48 20) &&
     Nat.ble corrAbs48 (Nat.mul 10 Q48) &&
     Nat.ble corrRawAbs48 (Nat.mul 100 Q48)) &&
    let epsPoly48 := Nat.add wa.epsGrid48 (Nat.mul dUlp wa.lipSlope48)
    let tPoly := Nat.mul 2 epsPoly48
    let tRot := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul 2 rotErr48) sAbs48) 48) 2
    let epsCorr48 :=
      Nat.add (Nat.add
        (Nat.add (Nat.shiftRight (Nat.mul wa.tNegQuarter48 (1 <<< 28)) 48) 2)
        (Nat.add (Nat.shiftRight (Nat.mul (Nat.add corrRawAbs48 (1 <<< 28)) wa.tNegQuarterErr48) 48) 2))
        1
    let totErr := Nat.add (Nat.add (Nat.add (Nat.add tPoly tRot) epsCorr48) wa.errRS0_48) 4
    Nat.ble totErr errBound48 &&
    let re1 := n48Sub (n48Mul rot.re sVal.re) (n48Mul rot.im sVal.im)
    let ms := n48Add re1 re1
    let zVal := n48Add ms corrTerm
    let zNeg := Nat.blt zVal B48
    let zAbs := if zNeg then Nat.sub B48 zVal else Nat.sub zVal B48
    Nat.blt errBound48 zAbs && (zNeg == wantNeg)

def checkTouchNudgeBracket (wa : SincWindowAnchor) (b : TouchNudgeBracket) : Bool :=
  Nat.ble b.pLo b.pHi &&
    checkTouchNudgeEndpoint wa b.mLo b.pLo b.dUlpLo b.sLo b.errBound48 b.initNeg &&
    checkTouchNudgeEndpoint wa b.mHi b.pHi b.dUlpHi b.sHi b.errBound48 (!b.initNeg)

/-- Soundness of `checkTouchNudgeEndpoint`: certifies the strict sign of `Zeta.hardyZ (pNum / wa.den)`
    from a single grid sample `sVal` at `t_m` + `centeredMainPoly_lip` (ZERO sinc sum!). -/
theorem checkTouchNudgeEndpoint_sound {wa : SincWindowAnchor}
    {m pNum dUlp errBound48 : Nat} {sVal : CN48} {wantNeg : Bool}
    (hwa : wa.Valid)
    (hGrid : ‖cn48Val sVal -
      centeredMainPoly wa.ν (((wa.t0Num : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)) +
        (m : ℝ) * ((wa.hNum : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)))‖ ≤
      (wa.epsGrid48 : ℝ) / Q48R)
    (hok : checkTouchNudgeEndpoint wa m pNum dUlp sVal errBound48 wantNeg = true) :
    if wantNeg then Zeta.hardyZ ((pNum : ℝ) / (wa.den : ℝ)) < 0
    else 0 < Zeta.hardyZ ((pNum : ℝ) / (wa.den : ℝ)) := by
  unfold checkTouchNudgeEndpoint at hok
  obtain ⟨hRng, hok⟩ := (Bool.and_eq_true _ _).mp hok
  simp only [Bool.and_eq_true] at hRng
  have hpLo : wa.pLoWin ≤ pNum := Nat.le_of_ble_eq_true hRng.1
  have hpHi : pNum ≤ wa.pHiWin := Nat.le_of_ble_eq_true hRng.2
  set lhs := Nat.shiftLeft pNum wa.tShift
  set rhs := Nat.mul (Nat.add wa.t0Num (Nat.mul m wa.hNum)) wa.den
  obtain ⟨hDiffB, hok⟩ := (Bool.and_eq_true _ _).mp hok
  have hDiffN : (if Nat.ble rhs lhs then Nat.sub lhs rhs else Nat.sub rhs lhs) ≤ Nat.shiftLeft dUlp wa.tShift :=
    Nat.le_of_ble_eq_true hDiffB
  set dp := Nat.sub pNum wa.pLoWin
  set rot := cosSinTurns48 (evalTurns96 wa dp)
  set p96 := evalP96 wa dp
  obtain ⟨corrRaw, hcorr, hok⟩ := opt1Bind_true hok
  set tnqN48 := if wa.ν % 2 == 0 then Nat.sub B48 wa.tNegQuarter48 else Nat.add B48 wa.tNegQuarter48
  obtain ⟨hG, hok⟩ := (Bool.and_eq_true _ _).mp hok
  simp only [Bool.and_eq_true] at hG
  obtain ⟨⟨⟨hsB, hRotB⟩, hCorrB⟩, hCorrRawB⟩ := hG
  obtain ⟨hBudB, hok⟩ := (Bool.and_eq_true _ _).mp hok
  have hBudN : Nat.add (Nat.add (Nat.add (Nat.add
      (Nat.mul 2 (Nat.add wa.epsGrid48 (Nat.mul dUlp wa.lipSlope48)))
      (Nat.add (Nat.shiftRight (Nat.mul (Nat.mul 2 (Nat.add wa.phiErr48 137))
        (Nat.add (n48Abs48 sVal.re) (n48Abs48 sVal.im))) 48) 2))
      (Nat.add (Nat.add
        (Nat.add (Nat.shiftRight (Nat.mul wa.tNegQuarter48 (1 <<< 28)) 48) 2)
        (Nat.add (Nat.shiftRight (Nat.mul (Nat.add (n48Abs48 corrRaw) (1 <<< 28)) wa.tNegQuarterErr48) 48) 2))
        1)) wa.errRS0_48) 4 ≤ errBound48 := Nat.le_of_ble_eq_true hBudB
  set tR : ℝ := (pNum : ℝ) / (wa.den : ℝ)
  set tmR : ℝ := (wa.t0Num : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ) + (m : ℝ) * ((wa.hNum : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ))
  have hdenR : (0 : ℝ) < (wa.den : ℝ) := Nat.cast_pos.mpr hwa.hdenPos
  have h2sPos : (0 : ℝ) < ((2 ^ wa.tShift : Nat) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0 < 2))
  have htDiff : |tR - tmR| ≤ (dUlp : ℝ) / (wa.den : ℝ) := by
    have hsp : tR - tmR = ((lhs : ℝ) - (rhs : ℝ)) / ((wa.den : ℝ) * ((2 ^ wa.tShift : Nat) : ℝ)) := by
      dsimp only [tR, tmR, lhs, rhs]; rw [nat_shiftLeft_mul, nat_mul_eq, nat_add_eq, nat_mul_eq]
      push_cast; field_simp [hdenR.ne', h2sPos.ne']
    have habs : |(lhs : ℝ) - (rhs : ℝ)| ≤ ((dUlp : ℝ) * ((2 ^ wa.tShift : Nat) : ℝ)) := by
      by_cases h : rhs ≤ lhs
      · rw [Nat.ble_eq.mpr h, ite_eq_left_iff.mpr (by intro h'; exact absurd rfl h'), nat_sub_eq] at hDiffN
        rw [abs_of_nonneg (by exact_mod_cast (sub_nonneg.mpr (Nat.cast_le (α := ℝ).mpr h)))]
        have : ((lhs - rhs : Nat) : ℝ) ≤ ((Nat.shiftLeft dUlp wa.tShift : Nat) : ℝ) := Nat.cast_le.mpr hDiffN
        rw [Nat.cast_sub h, nat_shiftLeft_mul, Nat.cast_mul] at this; exact this
      · have hlt : lhs < rhs := Nat.lt_of_not_le h
        rw [Bool.eq_false_iff.mpr (fun hc => h (Nat.le_of_ble_eq_true hc)),
          ite_eq_right_iff.mpr (by intro h'; cases h'), nat_sub_eq] at hDiffN
        rw [abs_of_neg (by linarith [show (lhs : ℝ) < (rhs : ℝ) by exact_mod_cast hlt])]
        have : ((rhs - lhs : Nat) : ℝ) ≤ ((Nat.shiftLeft dUlp wa.tShift : Nat) : ℝ) := Nat.cast_le.mpr hDiffN
        rw [Nat.cast_sub hlt.le, nat_shiftLeft_mul, Nat.cast_mul] at this; linarith
    rw [hsp, abs_div, abs_of_pos (mul_pos hdenR h2sPos)]
    calc |(lhs : ℝ) - (rhs : ℝ)| / ((wa.den : ℝ) * ((2 ^ wa.tShift : Nat) : ℝ))
        ≤ ((dUlp : ℝ) * ((2 ^ wa.tShift : Nat) : ℝ)) / ((wa.den : ℝ) * ((2 ^ wa.tShift : Nat) : ℝ)) :=
          div_le_div_of_nonneg_right habs (mul_pos hdenR h2sPos).le
      _ = (dUlp : ℝ) / (wa.den : ℝ) := mul_div_mul_right _ _ h2sPos.ne'
  have hPolyErr : ‖cn48Val sVal - centeredMainPoly wa.ν tR‖ ≤
      ((Nat.add wa.epsGrid48 (Nat.mul dUlp wa.lipSlope48) : Nat) : ℝ) / Q48R := by
    have hlip := centeredMainPoly_lip hwa.hν1 tmR tR
    have hlip2 : Real.sqrt (wa.ν : ℝ) * Real.log (wa.ν : ℝ) * |tR - tmR| ≤
        (dUlp : ℝ) * ((wa.lipSlope48 : ℝ) / Q48R) := by
      have h1 := mul_le_mul_of_nonneg_left htDiff
        (mul_nonneg (Real.sqrt_nonneg (wa.ν : ℝ)) (Real.log_nonneg (Nat.one_le_cast.mpr hwa.hν1)))
      have h2 : Real.sqrt (wa.ν : ℝ) * Real.log (wa.ν : ℝ) * ((dUlp : ℝ) / (wa.den : ℝ)) =
          (dUlp : ℝ) * (Real.sqrt (wa.ν : ℝ) * Real.log (wa.ν : ℝ) / (wa.den : ℝ)) := by ring
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hwa.hLip (Nat.cast_nonneg _))
    have htri := norm_sub_le_norm_sub_add_norm_sub (cn48Val sVal) (centeredMainPoly wa.ν tmR) (centeredMainPoly wa.ν tR)
    rw [norm_sub_rev (centeredMainPoly wa.ν tmR)] at htri
    rw [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc]
    linarith
  -- Identical 4-step Q48 arithmetic + Riemann-Siegel error triangle inequality as `checkSincEndpoint48_val_error`!
  have htLoLe : (wa.pLoWin : ℝ) / (wa.den : ℝ) ≤ tR := div_le_div_of_nonneg_right (Nat.cast_le.mpr hpLo) hdenR.le
  have htHiLe : tR ≤ (wa.pHiWin : ℝ) / (wa.den : ℝ) := div_le_div_of_nonneg_right (Nat.cast_le.mpr hpHi) hdenR.le
  have hsBd : ‖cn48Val sVal‖ ≤ 1000 := by
    have hle := Nat.le_of_ble_eq_true hsB
    have hleR : ((Nat.add (n48Abs48 sVal.re) (n48Abs48 sVal.im) : Nat) : ℝ) / Q48R ≤ 1000 := by
      rw [div_le_iff₀ Q48R_pos]
      have : ((Nat.add (n48Abs48 sVal.re) (n48Abs48 sVal.im) : Nat) : ℝ) ≤ (Nat.mul 1000 Q48 : Nat) := Nat.cast_le.mpr hle
      simpa [nat_mul_eq, Q48R] using this
    exact (cn48_norm_le_abs48 _).trans hleR
  have hRotAcc := hwa.hRot pNum hpLo hpHi
  have hRotNorm : ‖cn48Val rot‖ ≤ 1.05 := by
    have hle := Nat.le_of_ble_eq_true hRotB
    have h20 : (wa.phiErr48 + 137) * 20 ≤ Q48 :=
      le_trans (Nat.mul_le_mul_right 20 hle) (Nat.div_mul_le_self Q48 20)
    have hleR : ((wa.phiErr48 + 137 : Nat) : ℝ) / Q48R ≤ 1 / 20 := by
      have h20R : ((wa.phiErr48 + 137 : Nat) : ℝ) * 20 ≤ Q48R := by
        have := Nat.cast_le (α := ℝ).mpr h20
        rwa [Nat.cast_mul, Nat.cast_ofNat] at this
      rw [div_le_iff₀ Q48R_pos, show (1 / 20 : ℝ) * Q48R = Q48R / 20 by ring,
        le_div_iff₀ (by norm_num : (0 : ℝ) < 20)]
      exact h20R
    have htri := norm_add_le (expI (sincTargetPhase wa.ν tR)) (cn48Val rot - expI (sincTargetPhase wa.ν tR))
    rw [add_sub_cancel, norm_expI] at htri
    have h105 : (1 : ℝ) + 1 / 20 = 1.05 := by norm_num
    linarith only [htri, hRotAcc, hleR, h105]
  have hCorrNorm : |n48Val (n48Mul tnqN48 corrRaw)| ≤ 10 := by
    rw [n48Abs48_val, div_le_iff₀ Q48R_pos]
    have : (n48Abs48 (n48Mul tnqN48 corrRaw) : ℝ) ≤ (Nat.mul 10 Q48 : Nat) :=
      Nat.cast_le.mpr (Nat.le_of_ble_eq_true hCorrB)
    simpa [nat_mul_eq, Q48R] using this
  have hcorrRawBd : |n48Val corrRaw| ≤ 100 := by
    rw [n48Abs48_val, div_le_iff₀ Q48R_pos]
    have : (n48Abs48 corrRaw : ℝ) ≤ (Nat.mul 100 Q48 : Nat) := Nat.cast_le.mpr (Nat.le_of_ble_eq_true hCorrRawB)
    simpa [nat_mul_eq, Q48R] using this
  have htnqVal : n48Val tnqN48 = -((-1 : ℝ) ^ wa.ν) * ((wa.tNegQuarter48 : ℝ) / Q48R) :=
    n48Val_signedTnq hwa.hTnqLe
  have htnqLe1 : |n48Val tnqN48| ≤ 1 := by
    rw [htnqVal, abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le), div_le_one Q48R_pos]
    exact_mod_cast hwa.hTnqLe
  have hpRng : 0 ≤ Real.sqrt (tR / (2 * Real.pi)) - (wa.ν : ℝ) ∧ Real.sqrt (tR / (2 * Real.pi)) - (wa.ν : ℝ) ≤ 1 := by
    rw [← hwa.hFloor tR htLoLe htHiLe]
    exact ⟨sub_nonneg.mpr (Nat.floor_le (Real.sqrt_nonneg _)), by linarith [Nat.lt_floor_add_one (Real.sqrt (tR / (2 * Real.pi)))]⟩
  have hcorrRawSpec := correctionN48_spec hpRng.1 hpRng.2 (hwa.hP96 pNum hpLo hpHi) hcorr
  have hmulCorr : |n48Val (n48Mul tnqN48 corrRaw) -
      (-((-1 : ℝ) ^ wa.ν) * ((wa.tNegQuarter48 : ℝ) / Q48R)) * n48Val corrRaw| ≤ 1 / Q48R := by
    have hm := n48Mul_approx (n48Mul_noUnder_of_abs (x := tnqN48) (y := corrRaw)
      (by nlinarith only [htnqLe1, hcorrRawBd, abs_nonneg (n48Val tnqN48), abs_nonneg (n48Val corrRaw)]))
    rwa [htnqVal] at hm
  set corrTerm := n48Mul tnqN48 corrRaw
  have hcorrErr : |n48Val corrTerm - rsCorrTerm wa.ν tR| ≤
      ((Nat.add (Nat.add
        (Nat.add (Nat.shiftRight (Nat.mul wa.tNegQuarter48 (1 <<< 28)) 48) 2)
        (Nat.add (Nat.shiftRight (Nat.mul (Nat.add (n48Abs48 corrRaw) (1 <<< 28)) wa.tNegQuarterErr48) 48) 2))
        1 : Nat) : ℝ) / Q48R := by
    set pR : ℝ := Real.sqrt (tR / (2 * Real.pi)) - (wa.ν : ℝ)
    have hrsEq : rsCorrTerm wa.ν tR = (-((-1 : ℝ) ^ wa.ν)) * (tR / (2 * Real.pi)) ^ (-(1 / 4 : ℝ)) * correction pR := by
      unfold rsCorrTerm; dsimp only [pR]; ring
    rw [hrsEq]
    have hsp : n48Val corrTerm - (-((-1 : ℝ) ^ wa.ν)) * (tR / (2 * Real.pi)) ^ (-(1 / 4 : ℝ)) * correction pR =
        (n48Val corrTerm - (-((-1 : ℝ) ^ wa.ν) * ((wa.tNegQuarter48 : ℝ) / Q48R)) * n48Val corrRaw) +
        (-((-1 : ℝ) ^ wa.ν)) * (((wa.tNegQuarter48 : ℝ) / Q48R) * (n48Val corrRaw - correction pR)) +
        (-((-1 : ℝ) ^ wa.ν)) * (((wa.tNegQuarter48 : ℝ) / Q48R - (tR / (2 * Real.pi)) ^ (-(1 / 4 : ℝ))) * correction pR) := by ring
    rw [hsp]
    have htri := (abs_add_le
      ((n48Val corrTerm - (-((-1 : ℝ) ^ wa.ν) * ((wa.tNegQuarter48 : ℝ) / Q48R)) * n48Val corrRaw) +
       (-((-1 : ℝ) ^ wa.ν)) * (((wa.tNegQuarter48 : ℝ) / Q48R) * (n48Val corrRaw - correction pR)))
      ((-((-1 : ℝ) ^ wa.ν)) * (((wa.tNegQuarter48 : ℝ) / Q48R - (tR / (2 * Real.pi)) ^ (-(1 / 4 : ℝ))) * correction pR))).trans
      (add_le_add (abs_add_le
        (n48Val corrTerm - (-((-1 : ℝ) ^ wa.ν) * ((wa.tNegQuarter48 : ℝ) / Q48R)) * n48Val corrRaw)
        ((-((-1 : ℝ) ^ wa.ν)) * (((wa.tNegQuarter48 : ℝ) / Q48R) * (n48Val corrRaw - correction pR)))) le_rfl)
    have hsgn : |-((-1 : ℝ) ^ wa.ν)| = 1 := by rw [abs_neg, abs_pow, abs_neg, abs_one, one_pow]
    simp only [abs_mul, hsgn, one_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le)] at htri
    have hcpAbs : |correction pR| ≤ ((Nat.add (n48Abs48 corrRaw) (1 <<< 28) : Nat) : ℝ) / Q48R := by
      have h1 := abs_sub_abs_le_abs_sub (correction pR) (n48Val corrRaw)
      rw [abs_sub_comm] at hcorrRawSpec; rw [n48Abs48_val] at h1
      have h2 : ((Nat.add (n48Abs48 corrRaw) (1 <<< 28) : Nat) : ℝ) / Q48R =
          (n48Abs48 corrRaw : ℝ) / Q48R + ((2 ^ 28 : Nat) : ℝ) / Q48R := by
        rw [nat_add_eq, Nat.cast_add, add_div]; norm_num
      linarith
    have hm1 : ((wa.tNegQuarter48 : ℝ) / Q48R) * |n48Val corrRaw - correction pR| ≤
        ((Nat.add (Nat.shiftRight (Nat.mul wa.tNegQuarter48 (1 <<< 28)) 48) 2 : Nat) : ℝ) / Q48R := by
      have ha := mul_le_mul_of_nonneg_left hcorrRawSpec (div_nonneg (Nat.cast_nonneg wa.tNegQuarter48) Q48R_pos.le)
      have hb : ((wa.tNegQuarter48 : ℝ) / Q48R) * (((2 ^ 28 : Nat) : ℝ) / Q48R) ≤
          ((Nat.add (Nat.shiftRight (Nat.mul wa.tNegQuarter48 (1 <<< 28)) 48) 2 : Nat) : ℝ) / Q48R := by
        convert q48_mul_shift_le wa.tNegQuarter48 (1 <<< 28) using 3
      exact ha.trans hb
    have hm2 : |(wa.tNegQuarter48 : ℝ) / Q48R - (tR / (2 * Real.pi)) ^ (-(1 / 4 : ℝ))| * |correction pR| ≤
        ((Nat.add (Nat.shiftRight (Nat.mul (Nat.add (n48Abs48 corrRaw) (1 <<< 28)) wa.tNegQuarterErr48) 48) 2 : Nat) : ℝ) / Q48R := by
      have ha := mul_le_mul (hwa.hTnq tR htLoLe htHiLe) hcpAbs (abs_nonneg _)
        (div_nonneg (Nat.cast_nonneg wa.tNegQuarterErr48) Q48R_pos.le)
      rw [mul_comm ((wa.tNegQuarterErr48 : ℝ) / Q48R)] at ha
      exact ha.trans (q48_mul_shift_le (Nat.add (n48Abs48 corrRaw) (1 <<< 28)) wa.tNegQuarterErr48)
    set e1 := Nat.add (Nat.shiftRight (Nat.mul wa.tNegQuarter48 (1 <<< 28)) 48) 2
    set e2 := Nat.add (Nat.shiftRight (Nat.mul (Nat.add (n48Abs48 corrRaw) (1 <<< 28)) wa.tNegQuarterErr48) 48) 2
    have hesp : ((Nat.add (Nat.add e1 e2) 1 : Nat) : ℝ) / Q48R = (e1 : ℝ) / Q48R + (e2 : ℝ) / Q48R + 1 / Q48R := by
      simp only [nat_add_eq, Nat.cast_add, Nat.cast_one, add_div]
    linarith only [htri, hmulCorr, hm1, hm2, hesp]
  -- Q48 arithmetic for `zVal = 2 * re1 + corrTerm`
  set m1 := n48Mul rot.re sVal.re
  set m2 := n48Mul rot.im sVal.im
  set re1 := n48Sub m1 m2
  set ms := n48Add re1 re1
  set zVal := n48Add ms corrTerm
  have hrr := Complex.abs_re_le_norm (cn48Val rot); rw [cn48Val_re] at hrr
  have hri := Complex.abs_im_le_norm (cn48Val rot); rw [cn48Val_im] at hri
  have hsr := Complex.abs_re_le_norm (cn48Val sVal); rw [cn48Val_re] at hsr
  have hsi := Complex.abs_im_le_norm (cn48Val sVal); rw [cn48Val_im] at hsi
  have hm1 := n48Mul_approx (n48Mul_noUnder_of_abs (x := rot.re) (y := sVal.re)
    (by nlinarith only [hrr, hRotNorm, hsr, hsBd, abs_nonneg (n48Val rot.re), abs_nonneg (n48Val sVal.re)]))
  have hm2 := n48Mul_approx (n48Mul_noUnder_of_abs (x := rot.im) (y := sVal.im)
    (by nlinarith only [hri, hRotNorm, hsi, hsBd, abs_nonneg (n48Val rot.im), abs_nonneg (n48Val sVal.im)]))
  have h1Q : 1 / Q48R ≤ 1 := by rw [div_le_one Q48R_pos]; unfold Q48R Q48; norm_num
  have hm1A : |n48Val m1| ≤ 1051 := by
    have htri := abs_sub_abs_le_abs_sub (n48Val m1) (n48Val rot.re * n48Val sVal.re); rw [abs_mul] at htri
    have hmul := mul_le_mul (hrr.trans hRotNorm) (hsr.trans hsBd) (abs_nonneg _) (by norm_num)
    linarith only [htri, hm1, h1Q, hmul]
  have hm2A : |n48Val m2| ≤ 1051 := by
    have htri := abs_sub_abs_le_abs_sub (n48Val m2) (n48Val rot.im * n48Val sVal.im); rw [abs_mul] at htri
    have hmul := mul_le_mul (hri.trans hRotNorm) (hsi.trans hsBd) (abs_nonneg _) (by norm_num)
    linarith only [htri, hm2, h1Q, hmul]
  have hre1V : n48Val re1 = n48Val m1 - n48Val m2 := by
    apply n48Sub_val
    unfold n48Val B48R at hm1A hm2A
    have h1 := (le_div_iff₀ Q48R_pos).mp (abs_le.mp hm1A).1
    have h2 := (div_le_iff₀ Q48R_pos).mp (abs_le.mp hm2A).2
    have hBQ : (B48 : ℝ) = 4096 * Q48R := by unfold B48 Q48R Q48; norm_num
    exact_mod_cast (show (m2 : ℝ) ≤ (m1 : ℝ) + (B48 : ℝ) by nlinarith only [h1, h2, hBQ, Q48R_pos])
  have hre1Err : |n48Val re1 - (cn48Val rot * cn48Val sVal).re| ≤ 2 / Q48R := by
    rw [hre1V, Complex.mul_re, cn48Val_re, cn48Val_im, cn48Val_re, cn48Val_im]
    have hsp : n48Val m1 - n48Val m2 - (n48Val rot.re * n48Val sVal.re - n48Val rot.im * n48Val sVal.im) =
        (n48Val m1 - n48Val rot.re * n48Val sVal.re) - (n48Val m2 - n48Val rot.im * n48Val sVal.im) := by ring
    rw [hsp]; linarith [abs_sub (n48Val m1 - n48Val rot.re * n48Val sVal.re) (n48Val m2 - n48Val rot.im * n48Val sVal.im)]
  have hre1A : |n48Val re1| ≤ 1052 := by
    have h1 := abs_sub_abs_le_abs_sub (n48Val re1) (cn48Val rot * cn48Val sVal).re
    have h2 : |(cn48Val rot * cn48Val sVal).re| ≤ 1050 := by
      calc _ ≤ ‖cn48Val rot * cn48Val sVal‖ := Complex.abs_re_le_norm _
        _ = ‖cn48Val rot‖ * ‖cn48Val sVal‖ := norm_mul _ _
        _ ≤ 1.05 * 1000 := mul_le_mul hRotNorm hsBd (norm_nonneg _) (by norm_num)
        _ = 1050 := by norm_num
    linarith
  have hmsV : n48Val ms = n48Val re1 + n48Val re1 := n48Add_val_of_le hre1A hre1A (by norm_num)
  have hmsA : |n48Val ms| ≤ 2104 := by rw [hmsV]; exact (abs_add_le _ _).trans (by linarith)
  have hzV : n48Val zVal = n48Val ms + n48Val corrTerm := n48Add_val_of_le hmsA hCorrNorm (by norm_num)
  have hArith : |n48Val zVal - (2 * (cn48Val rot * cn48Val sVal).re + n48Val corrTerm)| ≤ 4 / Q48R := by
    rw [hzV, hmsV, show n48Val re1 + n48Val re1 + n48Val corrTerm - (2 * (cn48Val rot * cn48Val sVal).re + n48Val corrTerm) =
      2 * (n48Val re1 - (cn48Val rot * cn48Val sVal).re) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  -- Combine with `hardyZApproximantRS₀_eq_centered` + `abs_hardyZRemainderRS₀_le`:
  have hZDiff : |Zeta.hardyZ tR - (2 * (expI (sincTargetPhase wa.ν tR) * centeredMainPoly wa.ν tR).re + rsCorrTerm wa.ν tR)| ≤
      hardyZErrorBoundRS₀ tR := by
    rw [← hardyZApproximantRS₀_eq_centered (hwa.hFloor tR htLoLe htHiLe)]
    exact abs_hardyZRemainderRS₀_le (hwa.hT16 tR htLoLe htHiLe)
  have hCross : |2 * (cn48Val rot * cn48Val sVal).re - 2 * (expI (sincTargetPhase wa.ν tR) * centeredMainPoly wa.ν tR).re| ≤
      2 * ((wa.phiErr48 + 137 : Nat) : ℝ) / Q48R * ‖cn48Val sVal‖ +
      2 * ((Nat.add wa.epsGrid48 (Nat.mul dUlp wa.lipSlope48) : Nat) : ℝ) / Q48R := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← Complex.sub_re]
    have hNorm : ‖cn48Val rot * cn48Val sVal - expI (sincTargetPhase wa.ν tR) * centeredMainPoly wa.ν tR‖ ≤
        ((wa.phiErr48 + 137 : Nat) : ℝ) / Q48R * ‖cn48Val sVal‖ +
        ((Nat.add wa.epsGrid48 (Nat.mul dUlp wa.lipSlope48) : Nat) : ℝ) / Q48R := by
      have hsp : cn48Val rot * cn48Val sVal - expI (sincTargetPhase wa.ν tR) * centeredMainPoly wa.ν tR =
          (cn48Val rot - expI (sincTargetPhase wa.ν tR)) * cn48Val sVal +
          expI (sincTargetPhase wa.ν tR) * (cn48Val sVal - centeredMainPoly wa.ν tR) := by ring
      rw [hsp]; refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_expI, one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hRotAcc (norm_nonneg _)) hPolyErr
    have hmul := mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hNorm) zero_le_two
    have halg : 2 * (((wa.phiErr48 + 137 : Nat) : ℝ) / Q48R * ‖cn48Val sVal‖ +
        ((Nat.add wa.epsGrid48 (Nat.mul dUlp wa.lipSlope48) : Nat) : ℝ) / Q48R) =
        2 * ((wa.phiErr48 + 137 : Nat) : ℝ) / Q48R * ‖cn48Val sVal‖ +
        2 * ((Nat.add wa.epsGrid48 (Nat.mul dUlp wa.lipSlope48) : Nat) : ℝ) / Q48R := by ring
    linarith only [hmul, halg]
  have hRotTerm : 2 * ((wa.phiErr48 + 137 : Nat) : ℝ) / Q48R * ‖cn48Val sVal‖ ≤
      ((Nat.add (Nat.shiftRight (Nat.mul (Nat.mul 2 (Nat.add wa.phiErr48 137))
        (Nat.add (n48Abs48 sVal.re) (n48Abs48 sVal.im))) 48) 2 : Nat) : ℝ) / Q48R := by
    have h1 : 2 * ((wa.phiErr48 + 137 : Nat) : ℝ) / Q48R * ‖cn48Val sVal‖ =
        2 * (((Nat.add wa.phiErr48 137 : Nat) : ℝ) / Q48R) * ‖cn48Val sVal‖ := by ring
    rw [h1]
    exact (mul_le_mul_of_nonneg_left (cn48_norm_le_abs48 sVal)
      (show (0 : ℝ) ≤ 2 * (((Nat.add wa.phiErr48 137 : Nat) : ℝ) / Q48R) by positivity)).trans
      (q48_two_mul_shift_le (Nat.add wa.phiErr48 137) (Nat.add (n48Abs48 sVal.re) (n48Abs48 sVal.im)))
  have hTotalErr : |Zeta.hardyZ tR - n48Val zVal| ≤ (errBound48 : ℝ) / Q48R := by
    set tPolyN := Nat.mul 2 (Nat.add wa.epsGrid48 (Nat.mul dUlp wa.lipSlope48))
    set tRotN := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul 2 (Nat.add wa.phiErr48 137))
      (Nat.add (n48Abs48 sVal.re) (n48Abs48 sVal.im))) 48) 2
    set epsCorrN := Nat.add (Nat.add
      (Nat.add (Nat.shiftRight (Nat.mul wa.tNegQuarter48 (1 <<< 28)) 48) 2)
      (Nat.add (Nat.shiftRight (Nat.mul (Nat.add (n48Abs48 corrRaw) (1 <<< 28)) wa.tNegQuarterErr48) 48) 2)) 1
    have hBudR : ((Nat.add (Nat.add (Nat.add (Nat.add tPolyN tRotN) epsCorrN) wa.errRS0_48) 4 : Nat) : ℝ) / Q48R ≤
        (errBound48 : ℝ) / Q48R :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hBudN) Q48R_pos.le
    have hBudSp : ((Nat.add (Nat.add (Nat.add (Nat.add tPolyN tRotN) epsCorrN) wa.errRS0_48) 4 : Nat) : ℝ) / Q48R =
        (tPolyN : ℝ) / Q48R + (tRotN : ℝ) / Q48R + (epsCorrN : ℝ) / Q48R + (wa.errRS0_48 : ℝ) / Q48R + 4 / Q48R := by
      simp only [nat_add_eq, Nat.cast_add, Nat.cast_ofNat, add_div]
    have htPolyEq : (tPolyN : ℝ) / Q48R =
        2 * ((Nat.add wa.epsGrid48 (Nat.mul dUlp wa.lipSlope48) : Nat) : ℝ) / Q48R := by
      dsimp only [tPolyN]; rw [nat_mul_eq, Nat.cast_mul, Nat.cast_ofNat]
    have h1 := abs_sub_le (Zeta.hardyZ tR) (2 * (expI (sincTargetPhase wa.ν tR) * centeredMainPoly wa.ν tR).re + rsCorrTerm wa.ν tR) (n48Val zVal)
    have h2 := abs_sub_le (2 * (expI (sincTargetPhase wa.ν tR) * centeredMainPoly wa.ν tR).re + rsCorrTerm wa.ν tR)
      (2 * (cn48Val rot * cn48Val sVal).re + n48Val corrTerm) (n48Val zVal)
    have h3 : |(2 * (expI (sincTargetPhase wa.ν tR) * centeredMainPoly wa.ν tR).re + rsCorrTerm wa.ν tR) -
        (2 * (cn48Val rot * cn48Val sVal).re + n48Val corrTerm)| ≤
        |2 * (cn48Val rot * cn48Val sVal).re - 2 * (expI (sincTargetPhase wa.ν tR) * centeredMainPoly wa.ν tR).re| +
        |n48Val corrTerm - rsCorrTerm wa.ν tR| := by
      have hsp : (2 * (expI (sincTargetPhase wa.ν tR) * centeredMainPoly wa.ν tR).re + rsCorrTerm wa.ν tR) -
          (2 * (cn48Val rot * cn48Val sVal).re + n48Val corrTerm) =
          -(2 * (cn48Val rot * cn48Val sVal).re - 2 * (expI (sincTargetPhase wa.ν tR) * centeredMainPoly wa.ν tR).re) -
          (n48Val corrTerm - rsCorrTerm wa.ν tR) := by ring
      rw [hsp]; exact (abs_sub _ _).trans (by rw [abs_neg])
    rw [abs_sub_comm (2 * (cn48Val rot * cn48Val sVal).re + n48Val corrTerm)] at h2
    have h5 := hwa.hErrRS0 tR htLoLe htHiLe
    linarith only [h1, h2, h3, h5, hZDiff, hArith, hCross, hRotTerm, hcorrErr, hBudR, hBudSp, htPolyEq]
  -- Sign extraction from `Nat.blt errBound48 zAbs && (zNeg == wantNeg) = true`
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  have hltR : (errBound48 : ℝ) / Q48R <
      ((if Nat.blt zVal B48 then Nat.sub B48 zVal else Nat.sub zVal B48 : Nat) : ℝ) / Q48R :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr (Nat.blt_eq.mp hok.1)) Q48R_pos
  cases hw : wantNeg
  · simp only [Bool.false_eq_true, ite_false]
    have hnegF : Nat.blt zVal B48 = false := hok.2.trans hw
    have hge : B48 ≤ zVal := Nat.le_of_not_lt fun h => by rw [Nat.blt_eq.mpr h] at hnegF; cases hnegF
    simp only [hnegF, Bool.false_eq_true, ite_false] at hltR
    have hval : ((Nat.sub zVal B48 : Nat) : ℝ) / Q48R = n48Val zVal := by
      unfold n48Val B48R; rw [nat_sub_eq, Nat.cast_sub hge]
    rw [hval] at hltR; linarith [(abs_le.mp hTotalErr).1]
  · simp only [ite_true]
    have hnegT : Nat.blt zVal B48 = true := hok.2.trans hw
    have hltB : zVal < B48 := Nat.blt_eq.mp hnegT
    simp only [hnegT, ite_true] at hltR
    have hval : ((Nat.sub B48 zVal : Nat) : ℝ) / Q48R = -n48Val zVal := by
      unfold n48Val B48R; rw [nat_sub_eq, Nat.cast_sub hltB.le]; ring
    rw [hval] at hltR; linarith [(abs_le.mp hTotalErr).2]

/-- **Soundness of `checkTouchNudgeBracket`**: resolves a touching grid pair `(mLo, mHi)`
    with ZERO sinc evaluations, certifying a genuine critical-line zero inside `(pLo/den, pHi/den)`! -/
theorem checkTouchNudgeBracket_zero {wa : SincWindowAnchor} {b : TouchNudgeBracket}
    (hwa : wa.Valid)
    (hGridLo : ‖cn48Val b.sLo - centeredMainPoly wa.ν
      (((wa.t0Num : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)) + (b.mLo : ℝ) * ((wa.hNum : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)))‖ ≤
      (wa.epsGrid48 : ℝ) / Q48R)
    (hGridHi : ‖cn48Val b.sHi - centeredMainPoly wa.ν
      (((wa.t0Num : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)) + (b.mHi : ℝ) * ((wa.hNum : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)))‖ ≤
      (wa.epsGrid48 : ℝ) / Q48R)
    (hok : checkTouchNudgeBracket wa b = true) :
    ∃ t ∈ Set.Ioo ((b.pLo : ℝ) / (wa.den : ℝ)) ((b.pHi : ℝ) / (wa.den : ℝ)),
      riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by
  unfold checkTouchNudgeBracket at hok; simp only [Bool.and_eq_true] at hok
  have hleN : b.pLo ≤ b.pHi := Nat.le_of_ble_eq_true hok.1.1
  have hSignLo := checkTouchNudgeEndpoint_sound hwa hGridLo hok.1.2
  have hSignHi := checkTouchNudgeEndpoint_sound hwa hGridHi hok.2
  have hdenR : (0 : ℝ) < (wa.den : ℝ) := Nat.cast_pos.mpr hwa.hdenPos
  have hle : (b.pLo : ℝ) / (wa.den : ℝ) ≤ (b.pHi : ℝ) / (wa.den : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hleN) hdenR.le
  have hpLoWin : wa.pLoWin ≤ b.pLo := by
    have h1 := hok.1.2
    unfold checkTouchNudgeEndpoint at h1
    obtain ⟨hRng, _⟩ := (Bool.and_eq_true _ _).mp h1
    simp only [Bool.and_eq_true] at hRng
    exact Nat.le_of_ble_eq_true hRng.1
  have hloPos : 0 < (b.pLo : ℝ) / (wa.den : ℝ) := by
    have h16 := hwa.hT16 ((wa.pLoWin : ℝ) / (wa.den : ℝ)) le_rfl
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hwa.hWinOrd) hdenR.le)
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hposW : 0 < (wa.pLoWin : ℝ) / (wa.den : ℝ) := by linarith [(le_div_iff₀ h2pi).mp h16]
    exact lt_of_lt_of_le hposW (div_le_div_of_nonneg_right (Nat.cast_le.mpr hpLoWin) hdenR.le)
  have hprod : Zeta.hardyZ ((b.pLo : ℝ) / (wa.den : ℝ)) * Zeta.hardyZ ((b.pHi : ℝ) / (wa.den : ℝ)) < 0 := by
    cases h : b.initNeg <;> simp [h] at hSignLo hSignHi
    · exact mul_neg_of_pos_of_neg hSignLo hSignHi
    · exact mul_neg_of_neg_of_pos hSignLo hSignHi
  have hcont : ContinuousOn Zeta.hardyZ (Set.Icc ((b.pLo : ℝ) / (wa.den : ℝ)) ((b.pHi : ℝ) / (wa.den : ℝ))) :=
    continuousOn_hardyZ.mono fun x hx => hloPos.le.trans hx.1
  obtain ⟨t, ht, hzero⟩ : ∃ t ∈ Set.Icc ((b.pLo : ℝ) / (wa.den : ℝ)) ((b.pHi : ℝ) / (wa.den : ℝ)),
      Zeta.hardyZ t = 0 := by
    rcases mul_neg_iff.mp hprod with ⟨hp, hn⟩ | ⟨hn, hp⟩
    · exact intermediate_value_Icc' hle hcont ⟨hn.le, hp.le⟩
    · exact intermediate_value_Icc hle hcont ⟨hn.le, hp.le⟩
  have hne := ne_of_lt hprod
  have htIoo : t ∈ Set.Ioo ((b.pLo : ℝ) / (wa.den : ℝ)) ((b.pHi : ℝ) / (wa.den : ℝ)) :=
    ⟨lt_of_le_of_ne ht.1 (fun heq => left_ne_zero_of_mul hne (heq ▸ hzero)),
     lt_of_le_of_ne ht.2 (fun heq => right_ne_zero_of_mul hne (heq ▸ hzero))⟩
  exact ⟨t, htIoo, (hardyZ_eq_zero_iff_riemannZeta (hloPos.le.trans htIoo.1.le)).mp hzero⟩

/-- **Top-Level Closed Window Glue (`closedTopWindow_of_v53_and_tabQ48Fallback`)**:
    Combines `v5.3` coarse OS-FFT brackets with `TabQ48` close-pair brackets AND zero-sinc
    touching-grid nudge brackets into a complete `ValidWideZeroList` + Turing count +
    `MidErrBand.Good` + grouped `gvMidErrConstWeighted` + OAI Family 384 `CriticalLineOn` theorem! -/
theorem closedTopWindow_of_v53_and_tabQ48Fallback
    {lo hi sh H tMaxNum limQ30 tailHeight : ℕ} {Tmax : ℝ}
    {cert : OSWindowCert} {core : BluesteinCore} {pb : PackBundle}
    {a : ThetaAnchor} {logNu : F128} {wa : SincWindowAnchor}
    {coarseKept : List (Nat × Nat)} {tabFallback : List SincTabBracket}
    {touchNudges : List TouchNudgeBracket} {band : MidErrBand}
    (hH : 0 < H) (hT0 : 0 ≤ Tmax) (hTle : Tmax ≤ (tMaxNum : ℝ))
    (hDenEq : wa.den = 2 ^ (cert.tShift + sh))
    (hValid : cert.Valid) (hGuards : V53CertGuards cert)
    (hCore : buildBluesteinCore (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
      (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96) cert.K cert.M cert.cIdx = some core)
    (hPbSpec : ∀ (_hR8 : cert.R ≤ 8) (_hK1 : 1 ≤ cert.K) (_hKLe : cert.K ≤ 65536) (_hνLe : cert.ν ≤ 80000)
      (_hShift : cert.tShift ≤ 80) (_hduShift : cert.duShift ≤ 80) (_hM1 : 1 ≤ cert.M) (_hcIdx : cert.cIdx < cert.M)
      (_hν1 : 1 ≤ cert.ν) (_hνGe4 : 4 ≤ cert.ν)
      (_hAlphaLe : Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
        (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96 ≤ 2 ^ 100)
      (_hHalfDuLb : 2 ^ 77 ≤ Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1)
      (_hHalfDuUb : Nat.shiftRight (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)) 1 ≤ 2 ^ 98)
      (_hgapDiv : Nat.shiftLeft cert.maxGap80 16 ≤
        Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift) / 2 +
        (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift) / 2) / 1024)
      (_htcLe : tCenter cert ≤ 40000000001),
      let beta96 := Nat.shiftRight (Nat.shiftRight (Nat.mul (Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift))
        (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift))) 96) 1
      ∃ bins : Nat → Finset Nat,
        pb.kIdx = cert.K ∧
        (∀ k < cert.K, ∀ m ∈ bins k, 1 ≤ m ∧ m ≤ cert.ν) ∧
        (∀ k < cert.K, ∀ m ∈ bins k,
          |Real.log m - (duR cert / 2 + (k : ℝ) * (2 * (duR cert / 2)))| ≤
            ((Nat.shiftLeft cert.maxGap80 16 : Nat) : ℝ) / Q96R + 64 * ((m - 1 : Nat) : ℝ) / Q96R) ∧
        (∀ k1 < cert.K, ∀ k2 < cert.K, k1 ≠ k2 → Disjoint (bins k1) (bins k2)) ∧
        (∀ m, 1 ≤ m → m ≤ cert.ν → ∃ k < cert.K, m ∈ bins k) ∧
        pb.Good (tCenter cert) (duR cert / 2) ((beta96 : ℝ) / Q96R) cert.R bins)
    (hV53 : checkOSWindowWithCoreV53 cert core pb = true)
    (hSub : checkSubseqPairs coarseKept ((adjacentPairs cert.sampleIdxs).map (osGridPairAt cert sh)) = true)
    (hAnchor : a.Valid) (hlogNu : logNu.Encloses (Real.log (wa.ν : ℝ)))
    (hWaOk : checkSincWindowAnchor a logNu wa = true)
    (hTabGrid : ∀ b ∈ tabFallback,
      (∀ (j : Nat) (hj : j < b.sGridLo.length),
        ‖cn48Val (b.sGridLo[j]'hj) - centeredMainPoly wa.ν
          (((wa.t0Num : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)) + ((b.mStartLo + j : Nat) : ℝ) * ((wa.hNum : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)))‖ ≤
          (wa.epsGrid48 : ℝ) / Q48R) ∧
      (∀ (j : Nat) (hj : j < b.sGridHi.length),
        ‖cn48Val (b.sGridHi[j]'hj) - centeredMainPoly wa.ν
          (((wa.t0Num : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)) + ((b.mStartHi + j : Nat) : ℝ) * ((wa.hNum : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)))‖ ≤
          (wa.epsGrid48 : ℝ) / Q48R))
    (hTabOk : tabFallback.all (checkSincTabQ48Bracket wa) = true)
    (hNudgeGrid : ∀ b ∈ touchNudges,
      ‖cn48Val b.sLo - centeredMainPoly wa.ν
        (((wa.t0Num : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)) + (b.mLo : ℝ) * ((wa.hNum : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)))‖ ≤
        (wa.epsGrid48 : ℝ) / Q48R ∧
      ‖cn48Val b.sHi - centeredMainPoly wa.ν
        (((wa.t0Num : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)) + (b.mHi : ℝ) * ((wa.hNum : ℝ) / ((2 ^ wa.tShift : Nat) : ℝ)))‖ ≤
        (wa.epsGrid48 : ℝ) / Q48R)
    (hNudgeOk : touchNudges.all (checkTouchNudgeBracket wa) = true)
    (hBandRows : band.rows = mergeBracketLists coarseKept
      (mergeBracketLists (tabFallback.map fun b => (b.pLo, b.pHi)) (touchNudges.map fun b => (b.pLo, b.pHi))))
    (hGeom : checkOneShotGeomAux (lo * 2 ^ (cert.tShift + sh)) (hi * 2 ^ (cert.tShift + sh)) band.rows = true)
    (hCount : ZetaWindow.count (lo : ℝ) (hi : ℝ) ≤ band.rows.length)
    (hRows : checkMidErrBandRows (2 ^ (cert.tShift + sh)) band.base band.width band.count band.rows = true)
    (hMid : checkGVMidErrWeightedRatQ30 H tMaxNum (2 ^ (cert.tShift + sh)) limQ30 [band.virtualBox] = true) :
    let den := 2 ^ (cert.tShift + sh)
    ValidWideZeroList lo hi (band.rows.map (wideBoxOfRat den)) ∧
    ZetaWindow.count (lo : ℝ) (hi : ℝ) = band.rows.length ∧
    band.Good den ∧
    gvMidErrConstWeighted (H : ℝ) (([band].flatMap MidErrBand.rows).map (wideBoxOfRat den)) Tmax ≤
      (limQ30 : ℝ) / (2 : ℝ) ^ 30 ∧
    Buthe.CriticalLineOn hi tailHeight := by
  have hWaValid : wa.Valid := checkSincWindowAnchor_sound hAnchor hlogNu hWaOk
  have hFb : ∀ p ∈ mergeBracketLists (tabFallback.map fun b => (b.pLo, b.pHi)) (touchNudges.map fun b => (b.pLo, b.pHi)),
      ∃ t ∈ Set.Ioo ((p.1 : ℝ) / ((2 ^ (cert.tShift + sh) : Nat) : ℝ))
                     ((p.2 : ℝ) / ((2 ^ (cert.tShift + sh) : Nat) : ℝ)),
        riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by
    intro p hp
    rcases (mergeBracketLists_mem _ _ p).mp hp with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨b, hb, rfl⟩
      have hG := hTabGrid b hb
      have hZ := checkSincTabQ48Bracket_zero hWaValid hG.1 hG.2 (List.all_eq_true.mp hTabOk b hb)
      simpa [hDenEq] using hZ
    · rcases List.mem_map.mp h2 with ⟨b, hb, rfl⟩
      have hG := hNudgeGrid b hb
      have hZ := checkTouchNudgeBracket_zero hWaValid hG.1 hG.2 (List.all_eq_true.mp hNudgeOk b hb)
      simpa [hDenEq] using hZ
  exact closedTopWindow_of_v53_and_fallback hH hT0 hTle hValid hGuards hCore hPbSpec hV53 hSub hFb hBandRows hGeom hCount hRows hMid

end TouchNudgeAndGlue

end Buthe.Opt.OSFFTSincTabQ48
