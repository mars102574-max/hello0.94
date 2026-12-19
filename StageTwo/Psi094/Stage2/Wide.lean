import Psi094.Stage2.Trunc

/-! Adapted from the window-checking part of Opt.OSFFTSincTabQ48.
    The new bound on ν is paid for with a 240/10⁷ truncation term. -/
namespace Psi094.Stage2.Wide
open Buthe.Opt.OSFFTSincTabQ48 (evalWeights26Q48 evalWeights26Q48_len
  evalWeights26Q48_spec EPS_WEIGHT_TAB48)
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
  (Nat.ble 1 wa.ν && Nat.ble wa.ν 80000 &&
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
  hνMax : wa.ν ≤ 80000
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
  have hνMax : wa.ν ≤ 80000 := Nat.le_of_ble_eq_true hG.1.1.1.1.1.1.1.1.1.2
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
    let tTrunc := Nat.add (Nat.div (Nat.mul 240 Q48) 10000000) 2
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
  have hTrunc : 2 * Real.sqrt (wa.ν : ℝ) * (sincAliasErr (212 / 100) (45 / 100) + sincTruncErr 13 (212 / 100)) < 120 / 10000000 :=
    Psi094.Stage2.trunc_80000 hwa.hνMax
  have hRem :
      2 * ((wa.epsGrid48 : ℝ) / Q48R) * (∑ k ∈ stencilSet 13 uR, |gaussSinc (212 / 100) (uR - (k : ℝ))|) +
      (2 * (((EPS_WEIGHT_TAB48 : ℝ) / Q48R) * (∑ j : Fin (2 * 13), ‖cn48Val (sGrid[j.1]'(hLenS.symm ▸ j.2))‖) +
        (4 * (13 : ℝ)) / Q48R) + 4 / Q48R) +
      2 * (120 / 10000000 : ℝ) +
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
    have h3 : 2 * (120 / 10000000 : ℝ) ≤ ((Nat.add (Nat.div (Nat.mul 240 Q48) 10000000) 2 : Nat) : ℝ) / Q48R := by
      have hlt := Nat.lt_div_mul_add (a := Nat.mul 240 Q48) (by decide : 0 < 10000000)
      have hnat : Nat.mul 240 Q48 ≤ (Nat.div (Nat.mul 240 Q48) 10000000 + 2) * 10000000 := by
        rw [Nat.add_mul]
        exact le_trans hlt.le (Nat.add_le_add_left (by decide : 10000000 ≤ 2 * 10000000) _)
      have hleR : (240 : ℝ) * Q48R ≤ ((Nat.add (Nat.div (Nat.mul 240 Q48) 10000000) 2 : Nat) : ℝ) * 10000000 := by
        have := Nat.cast_le (α := ℝ).mpr hnat
        simpa only [nat_mul_eq, nat_add_eq, Nat.cast_mul, Nat.cast_ofNat, show (Q48 : ℝ) = Q48R from rfl] using this
      calc 2 * (120 / 10000000 : ℝ) = 240 / 10000000 := by norm_num
        _ ≤ ((Nat.add (Nat.div (Nat.mul 240 Q48) 10000000) 2 : Nat) : ℝ) / Q48R := by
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
    set tTruncN := Nat.add (Nat.div (Nat.mul 240 Q48) 10000000) 2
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


#print axioms checkSincTabQ48Bracket_zero
#print axioms checkTouchNudgeBracket_zero
end Psi094.Stage2.Wide
