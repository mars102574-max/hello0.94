import Psi094.Stage2.Trunc

import Psi094.Quarter.Root

namespace Psi094.Direct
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

theorem n48Add_val_of_le {x y : Nat} {A B : ℝ}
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
  lipSlope48 : Nat
  deriving Inhabited

@[inline] def evalTurns96 (wa : SincWindowAnchor) (dp : Nat) : Nat :=
  let t1 := Nat.div (Nat.mul wa.phi1T96 dp) wa.den
  let t2 := Nat.div (Nat.shiftRight (Nat.mul (Nat.mul wa.phi2T128 dp) dp) 32) (Nat.mul wa.den wa.den)
  Nat.land (Nat.add (Nat.add wa.phi0T96 t1) t2) MASK96

@[inline] def evalP96 (wa : SincWindowAnchor) (dp : Nat) : Nat :=
  Psi094.Quarter.part (Nat.add wa.pLoWin dp) wa.den wa.ν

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
      opt1Bind (log1p128 16 12 pOverNu) fun l1p =>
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
        let sqrtNuHi := Nat.sqrt wa.ν + 1
        let lipF := (logNu.smul sqrtNuHi).divNat wa.den
        let lipOk := Nat.ble lipF.absBound (Nat.shiftLeft wa.lipSlope48 80)
        Nat.ble (radErr128 + tailErr128) (Nat.shiftLeft wa.phiErr48 80) &&
          lipOk

end WindowAnchorDef

section WindowAnchorSound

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

theorem opt1Bind_true {α : Type} {o : Option α} {f : α → Bool}
    (h : opt1Bind o f = true) :
    ∃ a, o = some a ∧ f a = true := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

theorem opt2Bind_true {α β : Type} {o1 : Option α} {o2 : Option β} {f : α → β → Bool}
    (h : opt2Bind o1 o2 f = true) :
    ∃ a b, o1 = some a ∧ o2 = some b ∧ f a b = true := by
  cases o1 with
  | none => cases h
  | some a =>
    cases o2 with
    | none => cases h
    | some b => exact ⟨a, b, rfl, rfl, h⟩

theorem opt3Bind_true {α β γ : Type} {o1 : Option α} {o2 : Option β} {o3 : Option γ}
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

theorem checkSincWindowAnchor_sound {a : ThetaAnchor} {logNu : F128} {wa : SincWindowAnchor}
    (ha : a.Valid) (hlogNu : logNu.Encloses (Real.log (wa.ν : ℝ)))
    (hok : checkSincWindowAnchor a logNu wa = true) :
    wa.Valid := by
  unfold checkSincWindowAnchor at hok
  obtain ⟨hG, hO3⟩ := (Bool.and_eq_true _ _).mp hok
  obtain ⟨gLo, gHi, θLo, hgLo, hgHi, hθLo, hM1⟩ := opt3Bind_true hO3
  dsimp only at hM1
  obtain ⟨hRS, hO2⟩ := (Bool.and_eq_true _ _).mp hM1
  obtain ⟨l1p, hl1p, hM2⟩ := opt1Bind_true hO2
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
  obtain ⟨hPhiB, hLipB⟩ := hM2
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
  have hP96 : ∀ pNum : Nat, wa.pLoWin ≤ pNum → pNum ≤ wa.pHiWin →
      |((evalP96 wa (Nat.sub pNum wa.pLoWin) : Nat) : ℝ) / Q96R -
      (Real.sqrt (((pNum : ℝ) / (wa.den : ℝ)) / (2 * Real.pi)) - (wa.ν : ℝ))| ≤ 1 / Q48R := by
    intro p hp hp'
    rw [evalP96,nat_sub_eq,nat_add_eq,Nat.add_sub_of_le hp]
    apply Psi094.Quarter.part_spec hdenPos hνMax
    apply hFloor
    · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hp) hdenR.le
    · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hp') hdenR.le
  exact ⟨hν1, hνMax, hh1, hdenPos, htShift, hWinOrd, hNyq, hT16, hFloor, hErrRS0, hTnqLe, hTnq, hRot, hP96, hLip⟩

end WindowAnchorProof

#print axioms checkSincWindowAnchor_sound
end Psi094.Direct
