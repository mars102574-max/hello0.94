import Opt.OSFFTBridgeConv

/-! # OS-FFT Bridge — Window Theta Plan & Riemann–Siegel Remainder Bounds -/

namespace Buthe.StageTwo.Opt.OSBridge

open Complex Finset Native Enclosure Zeta.RiemannSiegel
open Buthe.StageTwo Buthe.StageTwo.Opt Buthe.StageTwo.Opt.OSKernel

set_option exponentiation.threshold 2048
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-! ### 4. Soundness of `buildWindowThetaPlan` and `evalThetaFast96` -/

/-- Exact `1`-Lipschitzness of `Real.arctan`: `|arctan a - arctan b| ≤ |a - b|`. -/
private theorem arctan_sub_le (a b : ℝ) : |Real.arctan a - Real.arctan b| ≤ |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.arctan) (f' := fun x => 1 / (1 + x ^ 2))
    (s := Set.univ) (C := 1)
    (fun x _ => (Real.hasDerivAt_arctan x).hasDerivWithinAt)
    (fun x _ => by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (1 + x ^ 2))]
      exact div_le_one_of_le₀ (by nlinarith [sq_nonneg x]) (by positivity))
    convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using h

/-- Elementary `2`-Lipschitzness of `Real.log` on `[1/2, ∞)` (zero calculus!). -/
private theorem abs_log_sub_log_le_two {u v : ℝ} (hu : 1 / 2 ≤ u) (hv : 1 / 2 ≤ v) :
    |Real.log u - Real.log v| ≤ 2 * |u - v| := by
  have h1 : ∀ a b : ℝ, 1 / 2 ≤ a → a ≤ b → Real.log b - Real.log a ≤ 2 * (b - a) := by
    intro a b ha hab
    have haPos : 0 < a := by linarith
    have hbPos : 0 < b := by linarith
    rw [← Real.log_div hbPos.ne' haPos.ne']
    have hle := Real.log_le_sub_one_of_pos (div_pos hbPos haPos)
    have hdiv : b / a - 1 = (b - a) / a := by field_simp [haPos.ne']
    rw [hdiv] at hle
    have h2 : (b - a) / a ≤ (b - a) / (1 / 2) :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) ha
    linarith
  rcases le_total u v with huv | hvu
  · have hnn : 0 ≤ Real.log v - Real.log u := sub_nonneg.mpr (Real.log_le_log (by linarith) huv)
    rw [abs_sub_comm, abs_of_nonneg hnn, abs_sub_comm, abs_of_nonneg (by linarith)]
    exact h1 u v hu huv
  · have hnn : 0 ≤ Real.log u - Real.log v := sub_nonneg.mpr (Real.log_le_log (by linarith) hvu)
    rw [abs_of_nonneg hnn, abs_of_nonneg (by linarith)]
    exact h1 v u hv hvu

/-- Slowly-varying constant tail of `riemannSiegelThetaApproximant 2 0 t`. -/
private noncomputable def constTail (t : ℝ) : ℝ :=
  1 / 4 * (Real.pi / 2 - Real.arctan (1 / (2 * t))) +
  (t / 2) / (12 * (1 / 16 + t ^ 2 / 4)) -
  (3 * (1 / 16) * (t / 2) - (t / 2) ^ 3) / (360 * (1 / 16 + t ^ 2 / 4) ^ 3)

private theorem thetaApprox_eq_main_sub_constTail {t : ℝ} (ht : 0 < t) :
    riemannSiegelThetaApproximant 2 0 t =
      t / 4 * Real.log (1 / 16 + t ^ 2 / 4) - t / 2 * (1 + Real.log Real.pi) - constTail t := by
  rw [BSN.riemannSiegelThetaApproximant_two_zero ht]; unfold constTail; ring

private theorem constTail_lip {t0 t tc Δ : ℝ} (ht0 : 100 ≤ t0) (ht : t0 ≤ t) (htc : t0 ≤ tc)
    (hΔ1 : 1 ≤ Δ) (hd : |t - tc| ≤ Δ) :
    |constTail t - constTail tc| ≤ 2 * Δ / t0 ^ 2 := by
  have ht0Pos : 0 < t0 := by linarith
  have htPos : 0 < t := by linarith
  have htcPos : 0 < tc := by linarith
  have h1 : |1 / 4 * (Real.pi / 2 - Real.arctan (1 / (2 * t))) -
      1 / 4 * (Real.pi / 2 - Real.arctan (1 / (2 * tc)))| ≤ (1 / 8) * Δ / t0 ^ 2 := by
    have heq : 1 / 4 * (Real.pi / 2 - Real.arctan (1 / (2 * t))) -
        1 / 4 * (Real.pi / 2 - Real.arctan (1 / (2 * tc))) =
        -(1 / 4) * (Real.arctan (1 / (2 * t)) - Real.arctan (1 / (2 * tc))) := by ring
    rw [heq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have ha := arctan_sub_le (1 / (2 * t)) (1 / (2 * tc))
    have hdiff : 1 / (2 * t) - 1 / (2 * tc) = -(t - tc) / (2 * t * tc) := by
      field_simp [htPos.ne', htcPos.ne']; ring
    rw [hdiff, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * t * tc)] at ha
    have hden : 2 * t0 ^ 2 ≤ 2 * t * tc := by nlinarith only [ht0Pos, ht, htc]
    have hbd : |t - tc| / (2 * t * tc) ≤ Δ / (2 * t0 ^ 2) :=
      (div_le_div_of_nonneg_right hd (by positivity)).trans (div_le_div_of_nonneg_left (by linarith) (by positivity) hden)
    have hmul : (1 / 4) * (Δ / (2 * t0 ^ 2)) = (1 / 8) * Δ / t0 ^ 2 := by ring
    linarith
  have h2 : |(t / 2) / (12 * (1 / 16 + t ^ 2 / 4)) - (tc / 2) / (12 * (1 / 16 + tc ^ 2 / 4))| ≤
      (1 / 6) * Δ / t0 ^ 2 := by
    have hu1 : 0 < 1 + 4 * t ^ 2 := by positivity
    have hu2 : 0 < 1 + 4 * tc ^ 2 := by positivity
    have hrew : (t / 2) / (12 * (1 / 16 + t ^ 2 / 4)) - (tc / 2) / (12 * (1 / 16 + tc ^ 2 / 4)) =
        (2 / 3) * (t - tc) * (1 - 4 * t * tc) / ((1 + 4 * t ^ 2) * (1 + 4 * tc ^ 2)) := by
      have h16t : 12 * (1 / 16 + t ^ 2 / 4) = 3 / 4 * (1 + 4 * t ^ 2) := by ring
      have h16c : 12 * (1 / 16 + tc ^ 2 / 4) = 3 / 4 * (1 + 4 * tc ^ 2) := by ring
      rw [h16t, h16c]; field_simp [hu1.ne', hu2.ne']; ring
    rw [hrew, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3),
      abs_of_pos (mul_pos hu1 hu2)]
    have hnum : |1 - 4 * t * tc| ≤ 4 * t * tc := by
      rw [abs_of_neg (by nlinarith only [ht0, ht, htc])]; nlinarith only [ht0, ht, htc]
    have hden : 16 * t ^ 2 * tc ^ 2 ≤ (1 + 4 * t ^ 2) * (1 + 4 * tc ^ 2) := by nlinarith only [sq_nonneg t, sq_nonneg tc]
    have hnumLe : (2 / 3) * |t - tc| * |1 - 4 * t * tc| ≤ (2 / 3) * Δ * (4 * t * tc) := by
      have h1a : (2 / 3) * |t - tc| ≤ (2 / 3) * Δ := by linarith
      exact mul_le_mul h1a hnum (abs_nonneg _) (by linarith)
    calc _ ≤ ((2 / 3) * Δ * (4 * t * tc)) / (16 * t ^ 2 * tc ^ 2) :=
          div_le_div₀ (by positivity) hnumLe (by positivity) hden
      _ = (1 / 6) * Δ / (t * tc) := by field_simp [htPos.ne', htcPos.ne']; ring
      _ ≤ (1 / 6) * Δ / t0 ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [ht0Pos, ht, htc])
  have hf3 : ∀ s : ℝ, t0 ≤ s →
      |(3 * (1 / 16) * (s / 2) - (s / 2) ^ 3) / (360 * (1 / 16 + s ^ 2 / 4) ^ 3)| ≤ (1 / 2000) * Δ / t0 ^ 2 := by
    intro s hs
    have hsPos : 0 < s := by linarith
    have hsGe : 100 ≤ s := by linarith
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 360 * (1 / 16 + s ^ 2 / 4) ^ 3)]
    have hnum : |3 * (1 / 16) * (s / 2) - (s / 2) ^ 3| ≤ s ^ 3 / 8 := by
      have hneg : 3 * (1 / 16) * (s / 2) - (s / 2) ^ 3 ≤ 0 := by nlinarith only [hsGe, sq_nonneg s]
      rw [abs_of_nonpos hneg]; nlinarith only [hsPos]
    have hden : 360 * (s ^ 2 / 4) ^ 3 ≤ 360 * (1 / 16 + s ^ 2 / 4) ^ 3 := by
      gcongr; linarith
    calc _ ≤ (s ^ 3 / 8) / (360 * (s ^ 2 / 4) ^ 3) := div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 1 / (45 * s ^ 3) := by field_simp [hsPos.ne']; ring
      _ ≤ 1 / (45 * (100 * t0 ^ 2)) := by
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          have h1 : t0 ^ 2 ≤ s ^ 2 := by nlinarith only [ht0Pos, hs]
          have h2 : 100 * t0 ^ 2 ≤ s * s ^ 2 := by nlinarith only [hsGe, h1, sq_nonneg t0]
          linarith [show s ^ 3 = s * s ^ 2 by ring]
      _ ≤ (1 / 2000) * Δ / t0 ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hΔ1, sq_nonneg t0]
  have h3 : |(3 * (1 / 16) * (t / 2) - (t / 2) ^ 3) / (360 * (1 / 16 + t ^ 2 / 4) ^ 3) -
      (3 * (1 / 16) * (tc / 2) - (tc / 2) ^ 3) / (360 * (1 / 16 + tc ^ 2 / 4) ^ 3)| ≤ (1 / 1000) * Δ / t0 ^ 2 := by
    have htri := (abs_sub _ _).trans (add_le_add (hf3 t ht) (hf3 tc htc))
    have hsum : (1 / 2000) * Δ / t0 ^ 2 + (1 / 2000) * Δ / t0 ^ 2 = (1 / 1000) * Δ / t0 ^ 2 := by ring
    linarith
  have hsp : constTail t - constTail tc =
      (1 / 4 * (Real.pi / 2 - Real.arctan (1 / (2 * t))) - 1 / 4 * (Real.pi / 2 - Real.arctan (1 / (2 * tc)))) +
      ((t / 2) / (12 * (1 / 16 + t ^ 2 / 4)) - (tc / 2) / (12 * (1 / 16 + tc ^ 2 / 4))) -
      ((3 * (1 / 16) * (t / 2) - (t / 2) ^ 3) / (360 * (1 / 16 + t ^ 2 / 4) ^ 3) -
       (3 * (1 / 16) * (tc / 2) - (tc / 2) ^ 3) / (360 * (1 / 16 + tc ^ 2 / 4) ^ 3)) := by
    unfold constTail; ring
  rw [hsp]
  refine ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  have hpos : 0 ≤ Δ / t0 ^ 2 := by positivity
  have hsum : (1 / 8) * Δ / t0 ^ 2 + (1 / 6) * Δ / t0 ^ 2 + (1 / 1000) * Δ / t0 ^ 2 ≤ 2 * Δ / t0 ^ 2 := by
    rw [mul_div_assoc, mul_div_assoc, mul_div_assoc, mul_div_assoc]; linarith
  linarith

/-- Soundness specification of `buildWindowThetaPlan` + `evalThetaFast96`!
    Note: assumes `cert.anchor.logU0.r < 2^80`, which is guaranteed whenever `checkOneSampleDirect` passes. -/
structure ThetaPlanValid (cert : OSWindowCert) (tp : WindowThetaPlan) : Prop where
  ht0Ge100 : 100 ≤ gridPoint cert 0
  htEndLe : gridPoint cert (cert.M - 1) ≤ 40000000000
  htcEq : (tp.tc96 : ℝ) / Q96R = tCenter cert
  htcEven : tp.tc96 % 2 = 0
  hlogUcLo : (6 : ℝ) ≤ (tp.logUc96 : ℝ) / Q96R
  htailLe : (tp.tailMag96 : ℝ) / Q96R ≤ 2
  htheta : ∀ m < cert.M,
    let dNeg := Nat.blt m cert.cIdx
    let dAbs := if dNeg then Nat.sub cert.cIdx m else Nat.sub m cert.cIdx
    let δMag96 := Nat.mul (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift)) dAbs
    let θ96 := evalThetaFast96 tp dNeg δMag96
    θ96 ≤ 2 ^ 137 ∧
    |(θ96 : ℝ) / Q96R - riemannSiegelThetaApproximant 2 0 (gridPoint cert m)| ≤
      (tp.thetaErr48 : ℝ) / Q48R

private theorem log1pSignedErr96_le {y : Nat} (_hy : y ≤ 2 ^ 94) :
    (log1pSignedErr96 y : ℝ) / Q96R ≤ 1 / 1000 := by
  unfold log1pSignedErr96; dsimp only
  split_ifs with h72 h82 h87 h90
  · have hyR : (y : ℝ) ≤ 2 ^ 72 := by exact_mod_cast (by simpa [nat_shiftLeft_mul] using Nat.le_of_ble_eq_true h72)
    have hx2 : (Nat.shiftRight (Nat.mul y y) 96 : ℝ) ≤ (2 ^ 72 : ℝ) ^ 2 / Q96R := by
      have h1 := (nat_shiftRight_bounds (Nat.mul y y) 96).1
      rw [nat_mul_eq, Nat.cast_mul] at h1
      have h2 : (y : ℝ) * (y : ℝ) ≤ (2 ^ 72 : ℝ) ^ 2 := by nlinarith only [hyR, Nat.cast_nonneg (α := ℝ) y]
      exact h1.trans (div_le_div_of_nonneg_right h2 Q96R_pos.le)
    have hx3 : (Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul y y) 96) y) 96 : ℝ) ≤
        ((2 ^ 72 : ℝ) ^ 2 / Q96R) * (2 ^ 72 : ℝ) / Q96R := by
      have h1 := (nat_shiftRight_bounds (Nat.mul (Nat.shiftRight (Nat.mul y y) 96) y) 96).1
      rw [nat_mul_eq, Nat.cast_mul] at h1
      exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul hx2 hyR (Nat.cast_nonneg _) (by positivity)) Q96R_pos.le)
    have hx3' : (Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul y y) 96) y) 96 : ℝ) ≤ 16777216 :=
      hx3.trans (by unfold Q96R; norm_num)
    calc ((Nat.add (Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul y y) 96) y) 96) 16 : Nat) : ℝ) / Q96R
        = ((Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul y y) 96) y) 96 : ℝ) + 16) / Q96R := by
            rw [nat_add_eq, Nat.cast_add]; norm_num
      _ ≤ (16777216 + 16) / Q96R := div_le_div_of_nonneg_right (by linarith) Q96R_pos.le
      _ ≤ 1 / 1000 := by unfold Q96R; norm_num
  · have hyR : (y : ℝ) ≤ 2 ^ 82 := by exact_mod_cast (by simpa [nat_shiftLeft_mul] using Nat.le_of_ble_eq_true h82)
    have hx2 : (Nat.shiftRight (Nat.mul y y) 96 : ℝ) ≤ (2 ^ 82 : ℝ) ^ 2 / Q96R := by
      have h1 := (nat_shiftRight_bounds (Nat.mul y y) 96).1
      rw [nat_mul_eq, Nat.cast_mul] at h1
      exact h1.trans (div_le_div_of_nonneg_right (by nlinarith only [hyR, Nat.cast_nonneg (α := ℝ) y]) Q96R_pos.le)
    have hx4 : (Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul y y) 96) (Nat.shiftRight (Nat.mul y y) 96)) 96 : ℝ) ≤
        ((2 ^ 82 : ℝ) ^ 2 / Q96R) ^ 2 / Q96R := by
      have h1 := (nat_shiftRight_bounds (Nat.mul (Nat.shiftRight (Nat.mul y y) 96) (Nat.shiftRight (Nat.mul y y) 96)) 96).1
      rw [nat_mul_eq, Nat.cast_mul] at h1
      exact h1.trans (div_le_div_of_nonneg_right (by rw [sq]; exact mul_le_mul hx2 hx2 (Nat.cast_nonneg _) (by positivity)) Q96R_pos.le)
    have hm : ((max (Nat.shiftLeft 1 24) (Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul y y) 96) (Nat.shiftRight (Nat.mul y y) 96)) 96) : Nat) : ℝ) ≤
        2 ^ 41 := by
      rw [Nat.cast_max]
      refine max_le ?_ (hx4.trans (by unfold Q96R; norm_num))
      rw [nat_shiftLeft_mul]; norm_num
    calc ((Nat.add (max (Nat.shiftLeft 1 24) (Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul y y) 96) (Nat.shiftRight (Nat.mul y y) 96)) 96)) 32 : Nat) : ℝ) / Q96R
        = (((max (Nat.shiftLeft 1 24) (Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul y y) 96) (Nat.shiftRight (Nat.mul y y) 96)) 96) : Nat) : ℝ) + 32) / Q96R := by
            rw [nat_add_eq, Nat.cast_add]; norm_num
      _ ≤ (2 ^ 41 + 32) / Q96R := div_le_div_of_nonneg_right (by linarith) Q96R_pos.le
      _ ≤ 1 / 1000 := by unfold Q96R; norm_num
  · have hyR : (y : ℝ) ≤ 2 ^ 87 := by exact_mod_cast (by simpa [nat_shiftLeft_mul] using Nat.le_of_ble_eq_true h87)
    have hx2 : (Nat.shiftRight (Nat.mul y y) 96 : ℝ) ≤ (2 ^ 87 : ℝ) ^ 2 / Q96R := by
      have h1 := (nat_shiftRight_bounds (Nat.mul y y) 96).1
      rw [nat_mul_eq, Nat.cast_mul] at h1
      exact h1.trans (div_le_div_of_nonneg_right (by nlinarith only [hyR, Nat.cast_nonneg (α := ℝ) y]) Q96R_pos.le)
    have hx4 : (Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul y y) 96) (Nat.shiftRight (Nat.mul y y) 96)) 96 : ℝ) ≤
        ((2 ^ 87 : ℝ) ^ 2 / Q96R) ^ 2 / Q96R := by
      have h1 := (nat_shiftRight_bounds (Nat.mul (Nat.shiftRight (Nat.mul y y) 96) (Nat.shiftRight (Nat.mul y y) 96)) 96).1
      rw [nat_mul_eq, Nat.cast_mul] at h1
      exact h1.trans (div_le_div_of_nonneg_right (by rw [sq]; exact mul_le_mul hx2 hx2 (Nat.cast_nonneg _) (by positivity)) Q96R_pos.le)
    have hx6 : (Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul y y) 96) (Nat.shiftRight (Nat.mul y y) 96)) 96)
        (Nat.shiftRight (Nat.mul y y) 96)) 96 : ℝ) ≤
        (((2 ^ 87 : ℝ) ^ 2 / Q96R) ^ 2 / Q96R) * ((2 ^ 87 : ℝ) ^ 2 / Q96R) / Q96R := by
      have h1 := (nat_shiftRight_bounds (Nat.mul (Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul y y) 96) (Nat.shiftRight (Nat.mul y y) 96)) 96)
        (Nat.shiftRight (Nat.mul y y) 96)) 96).1
      rw [nat_mul_eq, Nat.cast_mul] at h1
      exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul hx4 hx2 (Nat.cast_nonneg _) (by positivity)) Q96R_pos.le)
    have hm : ((max (Nat.shiftLeft 1 40) (Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul y y) 96) (Nat.shiftRight (Nat.mul y y) 96)) 96)
        (Nat.shiftRight (Nat.mul y y) 96)) 96) : Nat) : ℝ) ≤ 2 ^ 45 := by
      rw [Nat.cast_max]
      refine max_le ?_ (hx6.trans (by unfold Q96R; norm_num))
      rw [nat_shiftLeft_mul]; norm_num
    calc ((Nat.add (max (Nat.shiftLeft 1 40) (Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul y y) 96) (Nat.shiftRight (Nat.mul y y) 96)) 96)
        (Nat.shiftRight (Nat.mul y y) 96)) 96)) 64 : Nat) : ℝ) / Q96R
        = (((max (Nat.shiftLeft 1 40) (Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul y y) 96) (Nat.shiftRight (Nat.mul y y) 96)) 96)
            (Nat.shiftRight (Nat.mul y y) 96)) 96) : Nat) : ℝ) + 64) / Q96R := by
            rw [nat_add_eq, Nat.cast_add]; norm_num
      _ ≤ (2 ^ 45 + 64) / Q96R := div_le_div_of_nonneg_right (by linarith) Q96R_pos.le
      _ ≤ 1 / 1000 := by unfold Q96R; norm_num
  · rw [nat_add_eq, nat_shiftLeft_mul, Nat.cast_add]; unfold Q96R; norm_num
  · rw [nat_add_eq, nat_shiftLeft_mul, Nat.cast_add]; unfold Q96R; norm_num

private theorem evalThetaFast96_eq (tp : WindowThetaPlan) (dNeg : Bool) (δMag96 : Nat) :
    let tM96 := if dNeg then Nat.sub tp.tc96 δMag96 else Nat.add tp.tc96 δMag96
    let duMag96 := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.add tp.tc96 tM96) 1) δMag96) 97
    let x96 := Nat.shiftRight (Nat.mul duMag96 tp.invUc96) tp.invUcShift
    let resM := log1pSigned96 dNeg x96
    let logU96 := if resM.1 then Nat.sub tp.logUc96 resM.2 else Nat.add tp.logUc96 resM.2
    let mainPos := Nat.shiftRight (Nat.mul (Nat.shiftRight tM96 2) logU96) 96
    let subLin := Nat.shiftRight (Nat.mul (Nat.shiftRight tM96 1) onePlusLogPi96N) 96
    evalThetaFast96 tp dNeg δMag96 = Nat.sub (Nat.sub mainPos subLin) tp.tailMag96 := by
  unfold evalThetaFast96; dsimp only

private theorem if_none_eq_some {α : Type} {c : Prop} [Decidable c] {e : Option α} {v : α}
    (h : (if c then none else e) = some v) : ¬c ∧ e = some v := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; cases h
  · simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩

private theorem not_or5_true {a b c d e : Bool}
    (h : ¬((a || b || c || d || e) = true)) :
    a = false ∧ b = false ∧ c = false ∧ d = false ∧ e = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp_all

private theorem not_or3_true {a b c : Bool}
    (h : ¬((a || b || c) = true)) : a = false ∧ b = false ∧ c = false := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem not_blt_shiftLeft_one {x k : Nat}
    (h : Nat.blt (Nat.shiftLeft 1 k) x = false) : x ≤ 2 ^ k := by
  have h1 : ¬(Nat.shiftLeft 1 k < x) := fun hlt => by rw [Nat.blt_eq.mpr hlt] at h; cases h
  rw [nat_shiftLeft_mul, one_mul] at h1; exact Nat.le_of_not_lt h1

private theorem le_of_blt_false {a b : Nat} (h : Nat.blt a b = false) : b ≤ a :=
  Nat.le_of_not_lt fun hlt => by rw [Nat.blt_eq.mpr hlt] at h; cases h

private theorem ne_zero_of_beq_false {a : Nat} (h : Nat.beq a 0 = false) : a ≠ 0 :=
  fun h0 => by rw [Nat.beq_eq.mpr h0] at h; cases h

private theorem eq_zero_of_not_beq_false {a : Nat} (h : (!Nat.beq a 0) = false) : a = 0 := by
  have ht : Nat.beq a 0 = true := by cases hb : Nat.beq a 0 <;> simp_all
  exact Nat.eq_of_beq_eq_true ht

private theorem div_sub_div_eq_sub_mul_div {a b c q : ℝ} (hq : q ≠ 0) :
    a / q - b / c = (a - b * q / c) / q := by
  rw [sub_div, div_right_comm, mul_div_cancel_right₀ _ hq]

private theorem div_sub_div_eq_sub_div_mul {a b q : ℝ} (hq : q ≠ 0) :
    (a / q - b / q) / (b / q) = (a - b) / b := by
  rw [← sub_div, div_div_div_cancel_right₀ hq]

private theorem div_12_sub_div_12 {a b c q : ℝ} (hq : q ≠ 0) (hc : c ≠ 0) :
    a / (12 * q) - (b / q) / (12 * (c / q)) = (a - b * q / c) / (12 * q) := by
  field_simp [hq, hc]

private theorem one_div_sub_one_div_eq {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    1 / a - 1 / b = (b - a) / (a * b) := by
  field_simp [ha, hb]

private theorem div_sub_div_same_num {c a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    c / a - c / b = c * (b - a) / (a * b) := by
  field_simp [ha, hb]

private theorem mul_div_sub_div_eq {a b p c : ℝ} (hp : p ≠ 0) (hc : c ≠ 0) :
    a * b / p - a / c = (a / p) * (b - p / c) := by
  field_simp [hp, hc]

private theorem pow_2_div_tc_eq {a b c q : ℝ} (hc : c ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0)
    (h95 : a * b * 2 = q * q) :
    a / c / q = 1 / (2 * (c * b / q)) := by
  field_simp [hc, hb, hq]; linarith

private theorem cube_div_5_sq {t : ℝ} (ht : t ≠ 0) :
    ((t / 2) ^ 3 * (5 / t ^ 2) ^ 3) / 360 = 125 / (2880 * t ^ 3) := by
  field_simp [ht]; ring

private theorem cube_div_quarter_sq {t : ℝ} (ht : t ≠ 0) :
    (t / 2) ^ 3 / (360 * (t ^ 2 / 4) ^ 3) = 8 / (360 * t ^ 3) := by
  field_simp [ht]; ring

private theorem buildWindowThetaPlan_destruct {cert : OSWindowCert} {tp : WindowThetaPlan}
    (h : buildWindowThetaPlan cert = some tp) :
    let tcNum := Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)
    let tc96 := Nat.shiftLeft tcNum (Nat.sub 96 cert.tShift)
    let t2_96 := Nat.shiftRight tc96 1
    let uc96 := Nat.add (Nat.shiftLeft 1 92) (Nat.shiftRight (Nat.mul t2_96 t2_96) 96)
    let u0_96 := Nat.shiftLeft cert.anchor.u0.c.toNat 16
    let x0Neg := Nat.blt uc96 u0_96
    let du0 := if x0Neg then Nat.sub u0_96 uc96 else Nat.sub uc96 u0_96
    let x0_96 := Nat.div (Nat.shiftLeft du0 96) u0_96
    let logU0_96 := Nat.shiftLeft cert.anchor.logU0.c.toNat 16
    let res0 := log1pSigned96 x0Neg x0_96
    let logUc96 := if res0.1 then Nat.sub logU0_96 res0.2 else Nat.add logU0_96 res0.2
    let inv2tc96 := Nat.div (Nat.shiftLeft 1 (Nat.add 95 cert.tShift)) tcNum
    let atanC96 := arctan96Once inv2tc96
    let corr1C96 := Nat.div (Nat.div (Nat.shiftLeft t2_96 96) uc96) 12
    let uShift := Nat.log2 (Nat.shiftRight uc96 96)
    let invUcShift := Nat.add 96 uShift
    let invUc96 := Nat.div (Nat.shiftLeft 1 (Nat.add 192 uShift)) uc96
    let invUcRaw := Nat.div (Nat.shiftLeft 1 192) uc96
    let invUc3_96 := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul invUcRaw invUcRaw) 96) invUcRaw) 96
    let t2Cube := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul t2_96 t2_96) 96) t2_96) 96
    let t2Term := Nat.shiftRight (Nat.mul t2_96 3) 4
    let corr2Neg := Nat.blt t2Term t2Cube
    let corr2Mag := Nat.div (Nat.shiftRight (Nat.mul (if corr2Neg then Nat.sub t2Cube t2Term else Nat.sub t2Term t2Cube) invUc3_96) 96) 360
    let baseNegMag := Nat.add (Nat.shiftRight (Nat.sub halfPi96N atanC96) 2) corr1C96
    let tailMag96 := if corr2Neg then Nat.add baseNegMag corr2Mag else Nat.sub baseNegMag corr2Mag
    let t0Int := Nat.shiftRight cert.t0Num cert.tShift
    let tEndNum := Nat.add cert.t0Num (Nat.mul (Nat.sub cert.M 1) cert.hNum)
    let tEnd96 := Nat.shiftLeft tEndNum (Nat.sub 96 cert.tShift)
    let tEndInt := Nat.add (Nat.shiftRight tEndNum cert.tShift) 1
    let maxDeltaIdx := max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)
    let maxDelta96 := Nat.shiftLeft (Nat.mul maxDeltaIdx cert.hNum) (Nat.sub 96 cert.tShift)
    let maxDeltaInt := Nat.add (Nat.shiftRight (Nat.mul maxDeltaIdx cert.hNum) cert.tShift) 1
    let maxDu96 := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.add tc96 tEnd96) 1) maxDelta96) 97
    let maxX96 := Nat.shiftRight (Nat.mul maxDu96 invUc96) invUcShift
    let t0Sq := Nat.mul t0Int t0Int
    let lipErr48 := Nat.add (Nat.div (Nat.shiftLeft (Nat.mul 2 maxDeltaInt) 48) t0Sq) 4
    let t4Err48 := Nat.add (Nat.div (Nat.shiftLeft 12 48) (Nat.mul t0Sq t0Sq)) 2
    let ancErr48 := Nat.add (Nat.shiftRight (Nat.mul cert.anchor.logU0.r tEndInt) 34) 16
    let logSumErr96 := Nat.add (Nat.add (log1pSignedErr96 x0_96) (log1pSignedErr96 maxX96)) 32
    let logErr48 := Nat.add (Nat.shiftRight (Nat.mul logSumErr96 tEndInt) 50) 32
    let thetaErr48 := Nat.add (Nat.add (Nat.add lipErr48 t4Err48) ancErr48) logErr48
    (0 < cert.anchor.u0.c ∧ cert.anchor.u0.r = 0 ∧ 0 < cert.anchor.logU0.c ∧ uc96 ≠ 0 ∧ tcNum ≠ 0) ∧
    x0_96 ≤ 2 ^ 94 ∧
    (100 ≤ t0Int ∧ tEndInt ≤ 40000000000 ∧ maxX96 ≤ 2 ^ 94) ∧
    tp.tc96 = tc96 ∧ tp.uc96 = uc96 ∧ tp.invUc96 = invUc96 ∧ tp.invUcShift = invUcShift ∧
    tp.logUc96 = logUc96 ∧ tp.tailNeg = true ∧ tp.tailMag96 = tailMag96 ∧ tp.thetaErr48 = thetaErr48 := by
  intro tcNum tc96 t2_96 uc96 u0_96 x0Neg du0 x0_96 logU0_96 res0 logUc96 inv2tc96 atanC96 corr1C96
    uShift invUcShift invUc96 invUcRaw invUc3_96 t2Cube t2Term corr2Neg corr2Mag baseNegMag tailMag96
    t0Int tEndNum tEnd96 tEndInt maxDeltaIdx maxDelta96 maxDeltaInt maxDu96 maxX96
    t0Sq lipErr48 t4Err48 ancErr48 logSumErr96 logErr48 thetaErr48
  unfold buildWindowThetaPlan at h
  obtain ⟨h1, h⟩ := if_none_eq_some h
  obtain ⟨h2, h⟩ := if_none_eq_some h
  cases hres : log1pSigned96 x0Neg x0_96 with
  | mk lNeg lMag =>
    dsimp only [x0Neg, x0_96, du0, u0_96, uc96, t2_96, tc96, tcNum] at hres
    rw [hres] at h
    obtain ⟨h3, h⟩ := if_none_eq_some h
    obtain ⟨h1a, h1b, h1c, h1d, h1e⟩ := not_or5_true h1
    obtain ⟨h3a, h3b, h3c⟩ := not_or3_true h3
    have h2f : Nat.blt (Nat.shiftLeft 1 94) x0_96 = false := Bool.eq_false_iff.mpr h2
    have hres1 : res0 = (lNeg, lMag) := hres
    have hEq := Option.some.inj h
    refine ⟨⟨not_le.mp (of_decide_eq_false h1a), eq_zero_of_not_beq_false h1b,
      not_le.mp (of_decide_eq_false h1c), ne_zero_of_beq_false h1d, ne_zero_of_beq_false h1e⟩,
      not_blt_shiftLeft_one h2f,
      ⟨le_of_blt_false h3a, le_of_blt_false h3b, not_blt_shiftLeft_one h3c⟩,
      congrArg WindowThetaPlan.tc96 hEq.symm,
      congrArg WindowThetaPlan.uc96 hEq.symm,
      congrArg WindowThetaPlan.invUc96 hEq.symm,
      congrArg WindowThetaPlan.invUcShift hEq.symm,
      ?_,
      congrArg WindowThetaPlan.tailNeg hEq.symm,
      congrArg WindowThetaPlan.tailMag96 hEq.symm,
      congrArg WindowThetaPlan.thetaErr48 hEq.symm⟩
    have hL := congrArg WindowThetaPlan.logUc96 hEq.symm
    dsimp only [logUc96]; rw [hres1]; exact hL

theorem Q48R_eq_pow48 : Q48R = (2 : ℝ) ^ 48 := by
  unfold Q48R Q48; norm_num

theorem Q96R_eq_pow96 : Q96R = (2 : ℝ) ^ 96 := by
  change ((2 ^ 96 : Nat) : ℝ) = (2 : ℝ) ^ 96
  rw [Nat.cast_pow, Nat.cast_ofNat]

theorem Q96R_eq_Q48R_sq : Q96R = Q48R * Q48R := by
  rw [Q96R_eq_pow96, Q48R_eq_pow48, ← pow_add]

theorem pow_192_eq_Q96R_sq : ((2 ^ 192 : Nat) : ℝ) = Q96R * Q96R := by
  rw [Q96R_eq_pow96, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]

theorem two_mul_Q96R_eq_pow97 : ((2 ^ 97 : Nat) : ℝ) = 2 * Q96R := by
  rw [Q96R_eq_pow96, Nat.cast_pow, Nat.cast_ofNat, pow_succ']

theorem four_mul_pow94_eq_Q96R : (4 : ℝ) * (2 ^ 94 : ℝ) = Q96R := by
  rw [Q96R_eq_pow96, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add]

theorem Q48R_ge_2e14 : (200000000000000 : ℝ) ≤ Q48R := by
  rw [Q48R_eq_pow48]; norm_num

theorem Q48R_le_3e14 : Q48R ≤ (300000000000000 : ℝ) := by
  rw [Q48R_eq_pow48]; norm_num

theorem Q96R_ge_4e28 : (40000000000000000000000000000 : ℝ) ≤ Q96R := by
  rw [Q96R_eq_Q48R_sq]; nlinarith only [Q48R_ge_2e14]

theorem div_Q48R_le_of_le {a b : ℝ} (ha : a ≤ b * 200000000000000) (hb : 0 ≤ b) :
    a / Q48R ≤ b :=
  (div_le_iff₀ Q48R_pos).mpr (ha.trans (mul_le_mul_of_nonneg_left Q48R_ge_2e14 hb))

theorem div_Q96R_le_of_le {a b : ℝ} (ha : a ≤ b * 40000000000000000000000000000) (hb : 0 ≤ b) :
    a / Q96R ≤ b :=
  (div_le_iff₀ Q96R_pos).mpr (ha.trans (mul_le_mul_of_nonneg_left Q96R_ge_4e28 hb))

theorem div_Q96R_le_div_Q48R {a b : ℝ} (ha : a ≤ b * 200000000000000) (hb : 0 ≤ b) :
    a / Q96R ≤ b / Q48R := by
  rw [Q96R_eq_Q48R_sq, ← div_div]
  exact div_le_div_of_nonneg_right (div_Q48R_le_of_le ha hb) Q48R_pos.le

private theorem pow92_div_Q96R : ((Nat.shiftLeft 1 92 : Nat) : ℝ) / Q96R = 1 / 16 := by
  rw [nat_shiftLeft_mul, one_mul, Nat.cast_pow, Nat.cast_ofNat, Q96R_eq_pow96,
    show (96 : Nat) = 92 + 4 by rfl, pow_add, ← div_div, div_self (by positivity)]
  norm_num

private theorem inv2tc_bound : (1 / 200 + 1 / Q96R) * Q96R ≤ ((2 ^ 89 : Nat) : ℝ) := by
  have hq : Q96R = 128 * ((2 ^ 89 : Nat) : ℝ) := by
    rw [Q96R_eq_pow96, Nat.cast_pow, Nat.cast_ofNat,
      show (128 : ℝ) = (2 : ℝ) ^ 7 by norm_num, ← pow_add]
  have h89 : (1000 : ℝ) ≤ ((2 ^ 89 : Nat) : ℝ) := by
    have h48R : Q48R ≤ ((2 ^ 89 : Nat) : ℝ) := by
      rw [Q48R_eq_pow48, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) (by decide)
    linarith only [Q48R_ge_2e14, h48R]
  rw [add_mul, one_div_mul_cancel Q96R_pos.ne', hq]
  linarith only [h89]

private theorem halfPi96N_ge_Q96R : Q96R ≤ (halfPi96N : ℝ) := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hq : (1 : ℝ) / Q96R ≤ 1 / 2 := div_Q96R_le_of_le (by norm_num) (by norm_num)
  have h1 : (1 : ℝ) ≤ (halfPi96N : ℝ) / Q96R := by
    linarith only [hpi, hq, (abs_le.mp verifiedQ96Consts.halfPi).1]
  exact (one_le_div Q96R_pos).mp h1

private theorem exp_7_5_le_2500 : Real.exp 7.5 ≤ 2500 := by
  have he : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
  have h3 : Real.exp 3 ≤ 20.13 := by
    rw [show (3 : ℝ) = (3 : Nat) * 1 by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le he 3).trans (by norm_num)
  have h15 : Real.exp 15 ≤ (2500 : ℝ) ^ 2 := by
    rw [show (15 : ℝ) = (5 : Nat) * 3 by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos 3).le h3 5).trans (by norm_num)
  have hsq : (Real.exp 7.5) ^ 2 ≤ (2500 : ℝ) ^ 2 := by
    rw [sq, ← Real.exp_add, show (7.5 : ℝ) + 7.5 = 15 by norm_num]; exact h15
  nlinarith only [hsq, (Real.exp_pos 7.5).le]

private theorem maxU_le_exp_50 : 1 + (40000000000 : ℝ) ^ 2 / 4 ≤ Real.exp 50 := by
  have he : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h5 : (146 : ℝ) ≤ Real.exp 5 := by
    rw [show (5 : ℝ) = (5 : Nat) * 1 by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (146 : ℝ) ≤ (2.71 : ℝ) ^ 5).trans (pow_le_pow_left₀ (by norm_num) he 5)
  have h10 : (20000 : ℝ) ≤ Real.exp 10 := by
    rw [show (10 : ℝ) = (2 : Nat) * 5 by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (20000 : ℝ) ≤ (146 : ℝ) ^ 2).trans (pow_le_pow_left₀ (by norm_num) h5 2)
  have h50 : (20000 : ℝ) ^ 5 ≤ Real.exp 50 := by
    rw [show (50 : ℝ) = (5 : Nat) * 10 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) h10 5
  exact (by norm_num : 1 + (40000000000 : ℝ) ^ 2 / 4 ≤ (20000 : ℝ) ^ 5).trans h50

private theorem log_pi_le_1_16 : Real.log Real.pi ≤ 1.16 := by
  have hpi : Real.pi ≤ Real.exp 1.16 := by
    have h1 : Real.pi ≤ 3.15 := by linarith [Real.pi_lt_d2]
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.16) 5
    have hval : (3.15 : ℝ) ≤ ∑ i ∈ Finset.range 5, (1.16 : ℝ) ^ i / (i.factorial : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      norm_num
    exact h1.trans (hval.trans hsum)
  exact (Real.log_le_log Real.pi_pos hpi).trans (by rw [Real.log_exp])

private theorem maxTheta_mul_Q96R_le_pow137 :
    (40000000000 / 4 * 52 : ℝ) * Q96R ≤ ((2 ^ 137 : Nat) : ℝ) := by
  rw [Q96R_eq_pow96, Nat.cast_pow, Nat.cast_ofNat,
    show (137 : Nat) = 41 + 96 by rfl, pow_add]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

private theorem buildWindowThetaPlan_corr2_err {t2_96 uc96 : Nat} {tcR : ℝ}
    (htcGe100 : 100 ≤ tcR) (htcLe4e10 : tcR ≤ 40000000000)
    (ht2Eq : (t2_96 : ℝ) / Q96R = tcR / 2)
    (hucPosN : 0 < uc96)
    (hucErr : |(uc96 : ℝ) / Q96R - (1 / 16 + tcR ^ 2 / 4)| ≤ 1 / Q96R)
    (huc96Ge : 2499 * 2 ^ 96 ≤ uc96)
    (hcorr2True : Nat.shiftRight (Nat.mul t2_96 3) 4 <
      Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul t2_96 t2_96) 96) t2_96) 96) :
    let invUcRaw := Nat.div (Nat.shiftLeft 1 192) uc96
    let invUc3_96 := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul invUcRaw invUcRaw) 96) invUcRaw) 96
    let t2Cube := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul t2_96 t2_96) 96) t2_96) 96
    let t2Term := Nat.shiftRight (Nat.mul t2_96 3) 4
    let corr2Mag := Nat.div (Nat.shiftRight (Nat.mul (Nat.sub t2Cube t2Term) invUc3_96) 96) 360
    |(corr2Mag : ℝ) / Q96R - ((tcR / 2) ^ 3 - 3 * (1 / 16) * (tcR / 2)) / (360 * (1 / 16 + tcR ^ 2 / 4) ^ 3)| ≤
      1 / Q48R := by
  intro invUcRaw invUc3_96 t2Cube t2Term corr2Mag
  set ucR : ℝ := 1 / 16 + tcR ^ 2 / 4
  have hq96 : ((2 ^ 96 : Nat) : ℝ) = Q96R := rfl
  have hucGe : 2500 ≤ ucR := by dsimp only [ucR]; nlinarith only [htcGe100]
  have huc96Ge2 : (2499 : ℝ) ≤ (uc96 : ℝ) / Q96R := by
    have h1 : ((2499 * 2 ^ 96 : Nat) : ℝ) ≤ (uc96 : ℝ) := by exact_mod_cast huc96Ge
    rw [Nat.cast_mul, Nat.cast_ofNat, hq96] at h1
    exact (le_div_iff₀ Q96R_pos).mpr h1
  have hinvUcRawLe : (invUcRaw : ℝ) / Q96R ≤ 1 / ucR + 1 / Q96R := by
    have h1 : (invUcRaw : ℝ) ≤ ((2 ^ 192 : Nat) : ℝ) / (uc96 : ℝ) := by
      dsimp only [invUcRaw]; rw [nat_shiftLeft_mul, one_mul, le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self (2 ^ 192) uc96
    have h2 : (invUcRaw : ℝ) / Q96R ≤ 1 / ((uc96 : ℝ) / Q96R) := by
      have heq : ((2 ^ 192 : Nat) : ℝ) / (uc96 : ℝ) / Q96R = 1 / ((uc96 : ℝ) / Q96R) := by
        rw [pow_192_eq_Q96R_sq,
          one_div_div, div_right_comm, mul_div_cancel_right₀ _ Q96R_pos.ne']
      rw [← heq]; exact div_le_div_of_nonneg_right h1 Q96R_pos.le
    have h3 : 1 / ((uc96 : ℝ) / Q96R) - 1 / ucR ≤ 1 / Q96R := by
      have heq : 1 / ((uc96 : ℝ) / Q96R) - 1 / ucR = (ucR - (uc96 : ℝ) / Q96R) / (((uc96 : ℝ) / Q96R) * ucR) :=
        one_div_sub_one_div_eq (by linarith) (by linarith)
      rw [heq]
      have hden : (1 : ℝ) ≤ ((uc96 : ℝ) / Q96R) * ucR := by nlinarith only [huc96Ge2, hucGe]
      have habs : |(ucR - (uc96 : ℝ) / Q96R) / (((uc96 : ℝ) / Q96R) * ucR)| ≤ 1 / Q96R := by
        rw [abs_div, abs_of_pos (show (0 : ℝ) < (uc96 : ℝ) / Q96R * ucR by linarith), abs_sub_comm]
        exact (div_le_self (abs_nonneg _) hden).trans hucErr
      exact (le_abs_self _).trans habs
    linarith
  have ht2CubeLe : (t2Cube : ℝ) / Q96R ≤ (tcR / 2) ^ 3 := by
    have h1 := (nat_shiftRight_bounds (Nat.mul (Nat.shiftRight (Nat.mul t2_96 t2_96) 96) t2_96) 96).1
    have h2 := (nat_shiftRight_bounds (Nat.mul t2_96 t2_96) 96).1
    rw [nat_mul_eq, Nat.cast_mul, hq96] at h1 h2
    have hsq : ((Nat.shiftRight (Nat.mul t2_96 t2_96) 96 : Nat) : ℝ) / Q96R ≤ (tcR / 2) ^ 2 := by
      have : (t2_96 : ℝ) * (t2_96 : ℝ) / Q96R / Q96R = (tcR / 2) ^ 2 := by rw [← ht2Eq]; ring
      rw [← this]; exact div_le_div_of_nonneg_right h2 Q96R_pos.le
    have hcb : (t2Cube : ℝ) / Q96R ≤ ((Nat.shiftRight (Nat.mul t2_96 t2_96) 96 : Nat) : ℝ) / Q96R * ((t2_96 : ℝ) / Q96R) := by
      have : ((Nat.shiftRight (Nat.mul t2_96 t2_96) 96 : Nat) : ℝ) * (t2_96 : ℝ) / Q96R / Q96R =
          ((Nat.shiftRight (Nat.mul t2_96 t2_96) 96 : Nat) : ℝ) / Q96R * ((t2_96 : ℝ) / Q96R) := by ring
      rw [← this]; exact div_le_div_of_nonneg_right h1 Q96R_pos.le
    rw [ht2Eq] at hcb
    calc (t2Cube : ℝ) / Q96R ≤ ((Nat.shiftRight (Nat.mul t2_96 t2_96) 96 : Nat) : ℝ) / Q96R * (tcR / 2) := hcb
      _ ≤ (tcR / 2) ^ 2 * (tcR / 2) := mul_le_mul_of_nonneg_right hsq (by linarith)
      _ = (tcR / 2) ^ 3 := by ring
  have hinvUc3Le : (invUc3_96 : ℝ) / Q96R ≤ (1 / ucR + 1 / Q96R) ^ 3 := by
    have h1 := (nat_shiftRight_bounds (Nat.mul (Nat.shiftRight (Nat.mul invUcRaw invUcRaw) 96) invUcRaw) 96).1
    have h2 := (nat_shiftRight_bounds (Nat.mul invUcRaw invUcRaw) 96).1
    rw [nat_mul_eq, Nat.cast_mul, hq96] at h1 h2
    have hsq : ((Nat.shiftRight (Nat.mul invUcRaw invUcRaw) 96 : Nat) : ℝ) / Q96R ≤ (1 / ucR + 1 / Q96R) ^ 2 := by
      have : (invUcRaw : ℝ) * (invUcRaw : ℝ) / Q96R / Q96R = ((invUcRaw : ℝ) / Q96R) ^ 2 := by ring
      exact (div_le_div_of_nonneg_right h2 Q96R_pos.le).trans (by rw [this]; exact pow_le_pow_left₀ (by positivity) hinvUcRawLe 2)
    have hcb : (invUc3_96 : ℝ) / Q96R ≤ ((Nat.shiftRight (Nat.mul invUcRaw invUcRaw) 96 : Nat) : ℝ) / Q96R * ((invUcRaw : ℝ) / Q96R) := by
      have : ((Nat.shiftRight (Nat.mul invUcRaw invUcRaw) 96 : Nat) : ℝ) * (invUcRaw : ℝ) / Q96R / Q96R =
          ((Nat.shiftRight (Nat.mul invUcRaw invUcRaw) 96 : Nat) : ℝ) / Q96R * ((invUcRaw : ℝ) / Q96R) := by ring
      rw [← this]; exact div_le_div_of_nonneg_right h1 Q96R_pos.le
    calc (invUc3_96 : ℝ) / Q96R ≤ (1 / ucR + 1 / Q96R) ^ 2 * (1 / ucR + 1 / Q96R) :=
          hcb.trans (mul_le_mul hsq hinvUcRawLe (by positivity) (by positivity))
      _ = (1 / ucR + 1 / Q96R) ^ 3 := by ring
  by_cases hbig : 100000 < tcR
  · have hucBig : tcR ^ 2 / 4 ≤ ucR := by dsimp only [ucR]; linarith
    have hinvLe : 1 / ucR + 1 / Q96R ≤ 5 / tcR ^ 2 := by
      have h1 : 1 / ucR ≤ 4 / tcR ^ 2 := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
      have h2 : 1 / Q96R ≤ 1 / tcR ^ 2 := by
        rw [div_le_div_iff₀ Q96R_pos (by positivity), one_mul, one_mul]
        have hsq : tcR ^ 2 ≤ (40000000000 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) htcLe4e10 2
        have hq : (40000000000 : ℝ) ^ 2 ≤ Q96R :=
          (by norm_num : (40000000000 : ℝ) ^ 2 ≤ 40000000000000000000000000000).trans Q96R_ge_4e28
        exact hsq.trans hq
      have h41 : 4 / tcR ^ 2 + 1 / tcR ^ 2 = 5 / tcR ^ 2 := by ring
      linarith
    have hcorr2MagLe : (corr2Mag : ℝ) / Q96R ≤ 1 / Q48R := by
      have hd1 : (corr2Mag : ℝ) ≤ ((Nat.shiftRight (Nat.mul (Nat.sub t2Cube t2Term) invUc3_96) 96 : Nat) : ℝ) / 360 := by
        dsimp only [corr2Mag]; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 360)]; exact_mod_cast Nat.div_mul_le_self _ 360
      have hs1 := (nat_shiftRight_bounds (Nat.mul (Nat.sub t2Cube t2Term) invUc3_96) 96).1
      rw [nat_mul_eq, Nat.cast_mul, hq96] at hs1
      have hsubLe : ((Nat.sub t2Cube t2Term : Nat) : ℝ) / Q96R ≤ (tcR / 2) ^ 3 := by
        have : Nat.sub t2Cube t2Term ≤ t2Cube := Nat.sub_le _ _
        exact (div_le_div_of_nonneg_right (by exact_mod_cast this) Q96R_pos.le).trans ht2CubeLe
      have hprod : (corr2Mag : ℝ) / Q96R ≤ ((tcR / 2) ^ 3 * (5 / tcR ^ 2) ^ 3) / 360 := by
        have hA : (corr2Mag : ℝ) / Q96R ≤ (((Nat.sub t2Cube t2Term : Nat) : ℝ) / Q96R * ((invUc3_96 : ℝ) / Q96R)) / 360 := by
          have heq : ((Nat.sub t2Cube t2Term : Nat) : ℝ) * (invUc3_96 : ℝ) / Q96R / 360 / Q96R =
              (((Nat.sub t2Cube t2Term : Nat) : ℝ) / Q96R * ((invUc3_96 : ℝ) / Q96R)) / 360 := by ring
          rw [← heq]
          exact (div_le_div_of_nonneg_right hd1 Q96R_pos.le).trans
            (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hs1 (by norm_num)) Q96R_pos.le)
        exact hA.trans (div_le_div_of_nonneg_right (mul_le_mul hsubLe (hinvUc3Le.trans (pow_le_pow_left₀ (by positivity) hinvLe 3)) (by positivity) (by positivity)) (by norm_num))
      have hsimp : ((tcR / 2) ^ 3 * (5 / tcR ^ 2) ^ 3) / 360 = 125 / (2880 * tcR ^ 3) :=
        cube_div_5_sq (by linarith)
      rw [hsimp] at hprod
      calc (corr2Mag : ℝ) / Q96R ≤ 125 / (2880 * tcR ^ 3) := hprod
        _ ≤ 125 / (2880 * (100000 : ℝ) ^ 3) := div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hbig.le 3) (by norm_num))
        _ ≤ 1 / Q48R := by rw [div_le_div_iff₀ (by positivity) Q48R_pos, one_mul]; linarith only [Q48R_le_3e14]
    have hexPos : 0 ≤ ((tcR / 2) ^ 3 - 3 * (1 / 16) * (tcR / 2)) / (360 * ucR ^ 3) := by
      refine div_nonneg ?_ (by positivity); nlinarith only [htcGe100, sq_nonneg tcR]
    have hexLe : ((tcR / 2) ^ 3 - 3 * (1 / 16) * (tcR / 2)) / (360 * ucR ^ 3) ≤ 1 / Q48R := by
      have hnum : (tcR / 2) ^ 3 - 3 * (1 / 16) * (tcR / 2) ≤ (tcR / 2) ^ 3 := by linarith
      have hden : 360 * (tcR ^ 2 / 4) ^ 3 ≤ 360 * ucR ^ 3 := by gcongr
      calc _ ≤ (tcR / 2) ^ 3 / (360 * (tcR ^ 2 / 4) ^ 3) := div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 8 / (360 * tcR ^ 3) := cube_div_quarter_sq (by linarith)
        _ ≤ 8 / (360 * (100000 : ℝ) ^ 3) := div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hbig.le 3) (by norm_num))
        _ ≤ 1 / Q48R := by rw [div_le_div_iff₀ (by positivity) Q48R_pos, one_mul]; linarith only [Q48R_le_3e14]
    rw [abs_le]; constructor <;> linarith [show (0 : ℝ) ≤ (corr2Mag : ℝ) / Q96R by positivity]
  · have hbig : tcR ≤ 100000 := le_of_not_gt hbig
    have hinvUcErr : |(invUcRaw : ℝ) / Q96R - 1 / ucR| ≤ 2 / Q96R := by
      have hdiv := abs_nat_div_sub_le (Nat.shiftLeft 1 192) uc96 hucPosN
      have h1 : |(invUcRaw : ℝ) / Q96R - 1 / ((uc96 : ℝ) / Q96R)| ≤ 1 / Q96R := by
        have heq : (invUcRaw : ℝ) / Q96R - 1 / ((uc96 : ℝ) / Q96R) =
            ((invUcRaw : ℝ) - ((Nat.shiftLeft 1 192 : Nat) : ℝ) / (uc96 : ℝ)) / Q96R := by
          rw [nat_shiftLeft_mul, one_mul, pow_192_eq_Q96R_sq,
            one_div_div, sub_div, div_right_comm _ (uc96 : ℝ) Q96R, mul_div_cancel_right₀ _ Q96R_pos.ne']
        rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hdiv Q96R_pos.le
      have h2 : |1 / ((uc96 : ℝ) / Q96R) - 1 / ucR| ≤ 1 / Q96R := by
        have heq : 1 / ((uc96 : ℝ) / Q96R) - 1 / ucR = (ucR - (uc96 : ℝ) / Q96R) / (((uc96 : ℝ) / Q96R) * ucR) :=
          one_div_sub_one_div_eq (by linarith) (by linarith)
        rw [heq, abs_div, abs_of_pos (mul_pos (div_pos (Nat.cast_pos.mpr hucPosN) Q96R_pos) (by linarith)), abs_sub_comm]
        exact (div_le_self (abs_nonneg _) (by nlinarith only [huc96Ge2, hucGe])).trans hucErr
      exact (abs_sub_le ((invUcRaw : ℝ) / Q96R) (1 / ((uc96 : ℝ) / Q96R)) (1 / ucR)).trans (by linarith only [h1, h2])
    have hinvUc3Err : |(invUc3_96 : ℝ) / Q96R - 1 / ucR ^ 3| ≤ 10 / Q96R := by
      have hi1 : (invUcRaw : ℝ) / Q96R ≤ 1 := by
        have : 1 / ucR ≤ 1 / 2500 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hucGe
        have hq : (2 : ℝ) / Q96R ≤ 1 / 2 := div_Q96R_le_of_le (by norm_num) (by norm_num)
        linarith [(abs_le.mp hinvUcErr).2]
      have hu1 : 1 / ucR ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      set sq96 := Nat.shiftRight (Nat.mul invUcRaw invUcRaw) 96
      have hsqErr : |(sq96 : ℝ) / Q96R - 1 / ucR ^ 2| ≤ 5 / Q96R := by
        have hs := abs_nat_shiftRight_sub_le (Nat.mul invUcRaw invUcRaw) 96
        rw [hq96] at hs
        have hA : |(sq96 : ℝ) / Q96R - ((invUcRaw : ℝ) / Q96R) ^ 2| ≤ 1 / Q96R := by
          have heq : (sq96 : ℝ) / Q96R - ((invUcRaw : ℝ) / Q96R) ^ 2 =
              ((sq96 : ℝ) - ((Nat.mul invUcRaw invUcRaw : Nat) : ℝ) / Q96R) / Q96R := by
            rw [nat_mul_eq, Nat.cast_mul]; ring
          rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hs Q96R_pos.le
        have hB : |((invUcRaw : ℝ) / Q96R) ^ 2 - 1 / ucR ^ 2| ≤ 4 / Q96R := by
          rw [show ((invUcRaw : ℝ) / Q96R) ^ 2 - 1 / ucR ^ 2 = ((invUcRaw : ℝ) / Q96R - 1 / ucR) * ((invUcRaw : ℝ) / Q96R + 1 / ucR) by ring, abs_mul]
          have hsum : |(invUcRaw : ℝ) / Q96R + 1 / ucR| ≤ 2 := by rw [abs_of_nonneg (by positivity)]; linarith
          calc _ ≤ (2 / Q96R) * 2 := mul_le_mul hinvUcErr hsum (abs_nonneg _) (by positivity)
            _ = 4 / Q96R := by ring
        exact (abs_sub_le ((sq96 : ℝ) / Q96R) (((invUcRaw : ℝ) / Q96R) ^ 2) (1 / ucR ^ 2)).trans (by linarith only [hA, hB])
      have hsqLe : (sq96 : ℝ) / Q96R ≤ 1 := by
        have : 1 / ucR ^ 2 ≤ 1 / 2500 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith only [hucGe])
        have hq : (5 : ℝ) / Q96R ≤ 1 / 2 := div_Q96R_le_of_le (by norm_num) (by norm_num)
        linarith [(abs_le.mp hsqErr).2]
      have hs2 := abs_nat_shiftRight_sub_le (Nat.mul sq96 invUcRaw) 96
      rw [hq96] at hs2
      have hA : |(invUc3_96 : ℝ) / Q96R - ((sq96 : ℝ) / Q96R) * ((invUcRaw : ℝ) / Q96R)| ≤ 1 / Q96R := by
        have heq : (invUc3_96 : ℝ) / Q96R - ((sq96 : ℝ) / Q96R) * ((invUcRaw : ℝ) / Q96R) =
            ((invUc3_96 : ℝ) - ((Nat.mul sq96 invUcRaw : Nat) : ℝ) / Q96R) / Q96R := by
          rw [nat_mul_eq, Nat.cast_mul]; ring
        rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hs2 Q96R_pos.le
      have hB : |((sq96 : ℝ) / Q96R) * ((invUcRaw : ℝ) / Q96R) - 1 / ucR ^ 3| ≤ 7 / Q96R := by
        have hsp : ((sq96 : ℝ) / Q96R) * ((invUcRaw : ℝ) / Q96R) - 1 / ucR ^ 3 =
            ((sq96 : ℝ) / Q96R) * ((invUcRaw : ℝ) / Q96R - 1 / ucR) + ((sq96 : ℝ) / Q96R - 1 / ucR ^ 2) * (1 / ucR) := by ring
        rw [hsp]
        have h1 : |((sq96 : ℝ) / Q96R) * ((invUcRaw : ℝ) / Q96R - 1 / ucR)| ≤ 2 / Q96R := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          calc _ ≤ 1 * (2 / Q96R) := mul_le_mul hsqLe hinvUcErr (abs_nonneg _) (by norm_num)
            _ = 2 / Q96R := one_mul _
        have h2 : |((sq96 : ℝ) / Q96R - 1 / ucR ^ 2) * (1 / ucR)| ≤ 5 / Q96R := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ucR)]
          calc _ ≤ (5 / Q96R) * 1 := mul_le_mul hsqErr hu1 (by positivity) (by positivity)
            _ = 5 / Q96R := mul_one _
        exact (abs_add_le (((sq96 : ℝ) / Q96R) * ((invUcRaw : ℝ) / Q96R - 1 / ucR)) (((sq96 : ℝ) / Q96R - 1 / ucR ^ 2) * (1 / ucR))).trans (by linarith only [h1, h2])
      exact (abs_sub_le ((invUc3_96 : ℝ) / Q96R) (((sq96 : ℝ) / Q96R) * ((invUcRaw : ℝ) / Q96R)) (1 / ucR ^ 3)).trans (by linarith only [hA, hB])
    have ht2Le50k : tcR / 2 ≤ 50000 := by linarith
    have ht2DiffErr : |((Nat.sub t2Cube t2Term : Nat) : ℝ) / Q96R -
        ((tcR / 2) ^ 3 - 3 * (1 / 16) * (tcR / 2))| ≤ 60000 / Q96R := by
      have hs1 := abs_nat_shiftRight_sub_le (Nat.mul t2_96 t2_96) 96
      rw [hq96] at hs1
      have hsqE : |((Nat.shiftRight (Nat.mul t2_96 t2_96) 96 : Nat) : ℝ) / Q96R - (tcR / 2) ^ 2| ≤ 1 / Q96R := by
        have heq : ((Nat.shiftRight (Nat.mul t2_96 t2_96) 96 : Nat) : ℝ) / Q96R - (tcR / 2) ^ 2 =
            (((Nat.shiftRight (Nat.mul t2_96 t2_96) 96 : Nat) : ℝ) - ((Nat.mul t2_96 t2_96 : Nat) : ℝ) / Q96R) / Q96R := by
          rw [← ht2Eq, nat_mul_eq, Nat.cast_mul]; ring
        rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hs1 Q96R_pos.le
      have hs2 := abs_nat_shiftRight_sub_le (Nat.mul (Nat.shiftRight (Nat.mul t2_96 t2_96) 96) t2_96) 96
      rw [hq96] at hs2
      have hcbE : |(t2Cube : ℝ) / Q96R - (tcR / 2) ^ 3| ≤ 50001 / Q96R := by
        have hA : |(t2Cube : ℝ) / Q96R - ((Nat.shiftRight (Nat.mul t2_96 t2_96) 96 : Nat) : ℝ) / Q96R * (tcR / 2)| ≤ 1 / Q96R := by
          have heq : (t2Cube : ℝ) / Q96R - ((Nat.shiftRight (Nat.mul t2_96 t2_96) 96 : Nat) : ℝ) / Q96R * (tcR / 2) =
              ((t2Cube : ℝ) - ((Nat.mul (Nat.shiftRight (Nat.mul t2_96 t2_96) 96) t2_96 : Nat) : ℝ) / Q96R) / Q96R := by
            rw [← ht2Eq]; simp only [nat_mul_eq, Nat.cast_mul]; ring
          rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hs2 Q96R_pos.le
        have hB : |((Nat.shiftRight (Nat.mul t2_96 t2_96) 96 : Nat) : ℝ) / Q96R * (tcR / 2) - (tcR / 2) ^ 3| ≤ 50000 / Q96R := by
          rw [show ((Nat.shiftRight (Nat.mul t2_96 t2_96) 96 : Nat) : ℝ) / Q96R * (tcR / 2) - (tcR / 2) ^ 3 =
            (((Nat.shiftRight (Nat.mul t2_96 t2_96) 96 : Nat) : ℝ) / Q96R - (tcR / 2) ^ 2) * (tcR / 2) by ring,
            abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ tcR / 2)]
          calc _ ≤ (1 / Q96R) * 50000 := mul_le_mul hsqE ht2Le50k (by linarith) (by positivity)
            _ = 50000 / Q96R := by ring
        exact (abs_sub_le ((t2Cube : ℝ) / Q96R) (((Nat.shiftRight (Nat.mul t2_96 t2_96) 96 : Nat) : ℝ) / Q96R * (tcR / 2)) ((tcR / 2) ^ 3)).trans (by linarith only [hA, hB])
      have htmE : |(t2Term : ℝ) / Q96R - 3 * (1 / 16) * (tcR / 2)| ≤ 1 / Q96R := by
        have hs3 := abs_nat_shiftRight_sub_le (Nat.mul t2_96 3) 4
        have heq : (t2Term : ℝ) / Q96R - 3 * (1 / 16) * (tcR / 2) =
            ((t2Term : ℝ) - ((Nat.mul t2_96 3 : Nat) : ℝ) / ((2 ^ 4 : Nat) : ℝ)) / Q96R := by
          rw [← ht2Eq, nat_mul_eq, Nat.cast_mul]; norm_num; ring
        rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hs3 Q96R_pos.le
      rw [nat_sub_eq, Nat.cast_sub hcorr2True.le, sub_div]
      have hsp : (t2Cube : ℝ) / Q96R - (t2Term : ℝ) / Q96R - ((tcR / 2) ^ 3 - 3 * (1 / 16) * (tcR / 2)) =
          ((t2Cube : ℝ) / Q96R - (tcR / 2) ^ 3) - ((t2Term : ℝ) / Q96R - 3 * (1 / 16) * (tcR / 2)) := by ring
      rw [hsp]; exact (abs_sub ((t2Cube : ℝ) / Q96R - (tcR / 2) ^ 3) ((t2Term : ℝ) / Q96R - 3 * (1 / 16) * (tcR / 2))).trans (by linarith only [hcbE, htmE])
    have hdiv := abs_nat_div_sub_le (Nat.shiftRight (Nat.mul (Nat.sub t2Cube t2Term) invUc3_96) 96) 360 (by decide)
    have hsh := abs_nat_shiftRight_sub_le (Nat.mul (Nat.sub t2Cube t2Term) invUc3_96) 96
    rw [hq96] at hsh
    have hA : |(corr2Mag : ℝ) / Q96R - (((Nat.sub t2Cube t2Term : Nat) : ℝ) / Q96R * ((invUc3_96 : ℝ) / Q96R)) / 360| ≤ 2 / Q96R := by
      have h1 : |(corr2Mag : ℝ) / Q96R - ((Nat.shiftRight (Nat.mul (Nat.sub t2Cube t2Term) invUc3_96) 96 : Nat) : ℝ) / (360 * Q96R)| ≤ 1 / Q96R := by
        have heq : (corr2Mag : ℝ) / Q96R - ((Nat.shiftRight (Nat.mul (Nat.sub t2Cube t2Term) invUc3_96) 96 : Nat) : ℝ) / (360 * Q96R) =
            ((corr2Mag : ℝ) - ((Nat.shiftRight (Nat.mul (Nat.sub t2Cube t2Term) invUc3_96) 96 : Nat) : ℝ) / ((360 : Nat) : ℝ)) / Q96R := by norm_num; ring
        rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hdiv Q96R_pos.le
      have h2 : |((Nat.shiftRight (Nat.mul (Nat.sub t2Cube t2Term) invUc3_96) 96 : Nat) : ℝ) / (360 * Q96R) -
          (((Nat.sub t2Cube t2Term : Nat) : ℝ) / Q96R * ((invUc3_96 : ℝ) / Q96R)) / 360| ≤ 1 / Q96R := by
        have heq : ((Nat.shiftRight (Nat.mul (Nat.sub t2Cube t2Term) invUc3_96) 96 : Nat) : ℝ) / (360 * Q96R) -
            (((Nat.sub t2Cube t2Term : Nat) : ℝ) / Q96R * ((invUc3_96 : ℝ) / Q96R)) / 360 =
            (((Nat.shiftRight (Nat.mul (Nat.sub t2Cube t2Term) invUc3_96) 96 : Nat) : ℝ) -
              ((Nat.mul (Nat.sub t2Cube t2Term) invUc3_96 : Nat) : ℝ) / Q96R) / (360 * Q96R) := by
          rw [nat_mul_eq, Nat.cast_mul]; ring
        rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 360 * Q96R)]
        calc _ ≤ 1 / (360 * Q96R) := div_le_div_of_nonneg_right hsh (by positivity)
          _ ≤ 1 / Q96R := div_le_div_of_nonneg_left (by norm_num) Q96R_pos (by linarith [Q96R_pos])
      exact (abs_sub_le ((corr2Mag : ℝ) / Q96R)
        (((Nat.shiftRight (Nat.mul (Nat.sub t2Cube t2Term) invUc3_96) 96 : Nat) : ℝ) / (360 * Q96R))
        ((((Nat.sub t2Cube t2Term : Nat) : ℝ) / Q96R * ((invUc3_96 : ℝ) / Q96R)) / 360)).trans (by linarith only [h1, h2])
    have hB : |(((Nat.sub t2Cube t2Term : Nat) : ℝ) / Q96R * ((invUc3_96 : ℝ) / Q96R)) / 360 -
        ((tcR / 2) ^ 3 - 3 * (1 / 16) * (tcR / 2)) / (360 * ucR ^ 3)| ≤ (1 / 2) / Q48R := by
      have hsp : (((Nat.sub t2Cube t2Term : Nat) : ℝ) / Q96R * ((invUc3_96 : ℝ) / Q96R)) / 360 -
          ((tcR / 2) ^ 3 - 3 * (1 / 16) * (tcR / 2)) / (360 * ucR ^ 3) =
          ((((Nat.sub t2Cube t2Term : Nat) : ℝ) / Q96R) * ((invUc3_96 : ℝ) / Q96R - 1 / ucR ^ 3) +
           (((Nat.sub t2Cube t2Term : Nat) : ℝ) / Q96R - ((tcR / 2) ^ 3 - 3 * (1 / 16) * (tcR / 2))) * (1 / ucR ^ 3)) / 360 := by ring
      rw [hsp, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 360)]
      have hsubB : ((Nat.sub t2Cube t2Term : Nat) : ℝ) / Q96R ≤ 50000 ^ 3 := by
        have : Nat.sub t2Cube t2Term ≤ t2Cube := Nat.sub_le _ _
        exact ((div_le_div_of_nonneg_right (by exact_mod_cast this) Q96R_pos.le).trans ht2CubeLe).trans
          (pow_le_pow_left₀ (by linarith) ht2Le50k 3)
      have hu3Le : 1 / ucR ^ 3 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith only [hucGe, sq_nonneg ucR]
      have h1 : |(((Nat.sub t2Cube t2Term : Nat) : ℝ) / Q96R) * ((invUc3_96 : ℝ) / Q96R - 1 / ucR ^ 3)| ≤
          50000 ^ 3 * (10 / Q96R) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul hsubB hinvUc3Err (abs_nonneg _) (by positivity)
      have h2 : |(((Nat.sub t2Cube t2Term : Nat) : ℝ) / Q96R - ((tcR / 2) ^ 3 - 3 * (1 / 16) * (tcR / 2))) * (1 / ucR ^ 3)| ≤
          60000 / Q96R := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ucR ^ 3)]
        calc _ ≤ (60000 / Q96R) * 1 := mul_le_mul ht2DiffErr hu3Le (by positivity) (by positivity)
          _ = 60000 / Q96R := mul_one _
      have htri := (abs_add_le _ _).trans (add_le_add h1 h2)
      calc _ ≤ (50000 ^ 3 * (10 / Q96R) + 60000 / Q96R) / 360 := div_le_div_of_nonneg_right htri (by norm_num)
        _ = ((50000 ^ 3 * 10 + 60000) / 360 : ℝ) / Q96R := by ring
        _ ≤ (1 / 2) / Q48R := div_Q96R_le_div_Q48R (by norm_num) (by norm_num)
    have hq : (2 : ℝ) / Q96R ≤ (1 / 2) / Q48R := div_Q96R_le_div_Q48R (by norm_num) (by norm_num)
    exact (abs_sub_le ((corr2Mag : ℝ) / Q96R)
      ((((Nat.sub t2Cube t2Term : Nat) : ℝ) / Q96R * ((invUc3_96 : ℝ) / Q96R)) / 360)
      (((tcR / 2) ^ 3 - 3 * (1 / 16) * (tcR / 2)) / (360 * ucR ^ 3))).trans (by linarith only [hA, hB, hq])

private theorem buildWindowThetaPlan_sample_spec {cert : OSWindowCert} {tp : WindowThetaPlan}
    {uc96 x0_96 : Nat}
    (hShift : cert.tShift ≤ 80)
    (hrLt : cert.anchor.logU0.r < 2 ^ 80)
    (hx0Le : x0_96 ≤ 2 ^ 94)
    (hucPosN : 0 < uc96)
    (huc96Ge : 2499 * 2 ^ 96 ≤ uc96)
    (hucErr : |(uc96 : ℝ) / Q96R - (1 / 16 + (tCenter cert) ^ 2 / 4)| ≤ 1 / Q96R)
    (ht0Ge100 : 100 ≤ gridPoint cert 0)
    (htEndLe : gridPoint cert (cert.M - 1) ≤ 40000000000)
    (htcGe100 : 100 ≤ tCenter cert)
    (hlogUcErr : |(tp.logUc96 : ℝ) / Q96R - Real.log (1 / 16 + (tCenter cert) ^ 2 / 4)| ≤
      (cert.anchor.logU0.r : ℝ) / ((2 ^ 80 : Nat) : ℝ) + ((log1pSignedErr96 x0_96 : ℝ) + 6) / Q96R)
    (htailErr : |(tp.tailMag96 : ℝ) / Q96R - constTail (tCenter cert)| ≤ 2 / Q48R)
    (htailLe2 : (tp.tailMag96 : ℝ) / Q96R ≤ 2) :
    let tcNum := Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)
    let tc96 := Nat.shiftLeft tcNum (Nat.sub 96 cert.tShift)
    let t0Int := Nat.shiftRight cert.t0Num cert.tShift
    let tEndNum := Nat.add cert.t0Num (Nat.mul (Nat.sub cert.M 1) cert.hNum)
    let tEnd96 := Nat.shiftLeft tEndNum (Nat.sub 96 cert.tShift)
    let tEndInt := Nat.add (Nat.shiftRight tEndNum cert.tShift) 1
    let maxDeltaIdx := max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)
    let maxDelta96 := Nat.shiftLeft (Nat.mul maxDeltaIdx cert.hNum) (Nat.sub 96 cert.tShift)
    let maxDeltaInt := Nat.add (Nat.shiftRight (Nat.mul maxDeltaIdx cert.hNum) cert.tShift) 1
    let maxDu96 := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.add tc96 tEnd96) 1) maxDelta96) 97
    let uShift := Nat.log2 (Nat.shiftRight uc96 96)
    let invUcShift := Nat.add 96 uShift
    let invUc96 := Nat.div (Nat.shiftLeft 1 (Nat.add 192 uShift)) uc96
    let maxX96 := Nat.shiftRight (Nat.mul maxDu96 invUc96) invUcShift
    let t0Sq := Nat.mul t0Int t0Int
    let lipErr48 := Nat.add (Nat.div (Nat.shiftLeft (Nat.mul 2 maxDeltaInt) 48) t0Sq) 4
    let t4Err48 := Nat.add (Nat.div (Nat.shiftLeft 12 48) (Nat.mul t0Sq t0Sq)) 2
    let ancErr48 := Nat.add (Nat.shiftRight (Nat.mul cert.anchor.logU0.r tEndInt) 34) 16
    let logSumErr96 := Nat.add (Nat.add (log1pSignedErr96 x0_96) (log1pSignedErr96 maxX96)) 32
    let logErr48 := Nat.add (Nat.shiftRight (Nat.mul logSumErr96 tEndInt) 50) 32
    let thetaErr48 := Nat.add (Nat.add (Nat.add lipErr48 t4Err48) ancErr48) logErr48
    (100 ≤ t0Int) →
    (gridPoint cert (cert.M - 1) < (tEndInt : ℝ)) →
    (maxX96 ≤ 2 ^ 94) →
    ((tc96 : ℝ) / Q96R = tCenter cert) →
    (tc96 % 2 = 0) →
    (tp.tc96 = tc96) →
    (tp.invUc96 = invUc96) →
    (tp.invUcShift = invUcShift) →
    (tp.thetaErr48 = thetaErr48) →
    ∀ m < cert.M,
      let dNeg := Nat.blt m cert.cIdx
      let dAbs := if dNeg then Nat.sub cert.cIdx m else Nat.sub m cert.cIdx
      let δMag96 := Nat.mul (Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift)) dAbs
      let θ96 := evalThetaFast96 tp dNeg δMag96
      θ96 ≤ 2 ^ 137 ∧
      |(θ96 : ℝ) / Q96R - riemannSiegelThetaApproximant 2 0 (gridPoint cert m)| ≤
        (tp.thetaErr48 : ℝ) / Q48R := by
  intro tcNum tc96 t0Int tEndNum tEnd96 tEndInt maxDeltaIdx maxDelta96 maxDeltaInt maxDu96
    uShift invUcShift invUc96 maxX96 t0Sq lipErr48 t4Err48 ancErr48 logSumErr96 logErr48 thetaErr48
    ht0IntGe htEndLtInt hmaxXLe htcEq htcEven htpTc htpInv htpSh htpErrEq m hm
    dNeg dAbs δMag96 θ96
  have hq96 : ((2 ^ 96 : Nat) : ℝ) = Q96R := rfl
  set ucR : ℝ := 1 / 16 + (tCenter cert) ^ 2 / 4
  have hucGe : 2500 ≤ ucR := by dsimp only [ucR]; nlinarith only [htcGe100]
  have htM100 : 100 ≤ gridPoint cert m := ht0Ge100.trans (gridPoint_mono cert (Nat.zero_le _))
  have htMLtEnd : gridPoint cert m ≤ gridPoint cert (cert.M - 1) := gridPoint_mono cert (Nat.le_sub_one_of_lt hm)
  have htMLtInt : gridPoint cert m < (tEndInt : ℝ) := htMLtEnd.trans_lt htEndLtInt
  have htMLe4e10 : gridPoint cert m ≤ 40000000000 := htMLtEnd.trans htEndLe
  set tM96 := if dNeg then Nat.sub tp.tc96 δMag96 else Nat.add tp.tc96 δMag96
  have htM96Eq : tM96 = Nat.shiftLeft (cert.t0Num + m * cert.hNum) (Nat.sub 96 cert.tShift) := by
    dsimp only [tM96, δMag96, dAbs, dNeg]; rw [htpTc]; dsimp only [tc96, tcNum]
    by_cases hlt : m < cert.cIdx
    · simp only [Nat.blt_eq.mpr hlt, ite_true, nat_add_eq, nat_mul_eq, nat_shiftLeft_mul]
      rw [nat_sub_eq, nat_sub_eq, nat_sub_eq]
      have h2 : (cert.t0Num + cert.cIdx * cert.hNum) - (cert.cIdx - m) * cert.hNum = cert.t0Num + m * cert.hNum := by
        have hcm : (cert.cIdx - m) * cert.hNum + m * cert.hNum = cert.cIdx * cert.hNum := by
          rw [← add_mul, Nat.sub_add_cancel hlt.le]
        clear * - hcm; omega
      calc (cert.t0Num + cert.cIdx * cert.hNum) * 2 ^ (96 - cert.tShift) -
            cert.hNum * 2 ^ (96 - cert.tShift) * (cert.cIdx - m)
          = ((cert.t0Num + cert.cIdx * cert.hNum) - (cert.cIdx - m) * cert.hNum) * 2 ^ (96 - cert.tShift) := by
              rw [Nat.sub_mul]; congr 1; ring
        _ = (cert.t0Num + m * cert.hNum) * 2 ^ (96 - cert.tShift) := by rw [h2]
    · have hb : Nat.blt m cert.cIdx = false := Bool.eq_false_iff.mpr fun hc => hlt (Nat.blt_eq.mp hc)
      have hle : cert.cIdx ≤ m := Nat.le_of_not_lt hlt
      simp only [hb, Bool.false_eq_true, ite_false, nat_add_eq, nat_mul_eq, nat_shiftLeft_mul]
      rw [nat_sub_eq, nat_sub_eq]
      have h2 : (cert.t0Num + cert.cIdx * cert.hNum) + (m - cert.cIdx) * cert.hNum = cert.t0Num + m * cert.hNum := by
        have hcm : cert.cIdx * cert.hNum + (m - cert.cIdx) * cert.hNum = m * cert.hNum := by
          rw [← add_mul, Nat.add_sub_cancel' hle]
        clear * - hcm; omega
      calc (cert.t0Num + cert.cIdx * cert.hNum) * 2 ^ (96 - cert.tShift) +
            cert.hNum * 2 ^ (96 - cert.tShift) * (m - cert.cIdx)
          = ((cert.t0Num + cert.cIdx * cert.hNum) + (m - cert.cIdx) * cert.hNum) * 2 ^ (96 - cert.tShift) := by
              rw [Nat.add_mul]; congr 1; ring
        _ = (cert.t0Num + m * cert.hNum) * 2 ^ (96 - cert.tShift) := by rw [h2]
  have htM96R : (tM96 : ℝ) / Q96R = gridPoint cert m := by
    rw [htM96Eq]; exact gridPoint_exact_shift (cert.t0Num + m * cert.hNum) cert.tShift hShift
  have htM96Even : tM96 % 2 = 0 := by
    rw [htM96Eq, nat_shiftLeft_mul, nat_sub_eq,
      show 96 - cert.tShift = (95 - cert.tShift) + 1 by clear * - hShift; omega,
      pow_succ, ← mul_assoc]; exact Nat.mul_mod_left _ 2
  have hδ96R : (δMag96 : ℝ) / Q96R = |gridPoint cert m - tCenter cert| := by
    have h1 : δMag96 = Nat.shiftLeft (dAbs * cert.hNum) (Nat.sub 96 cert.tShift) := by
      dsimp only [δMag96]; simp only [nat_mul_eq, nat_shiftLeft_mul]; ring
    rw [h1, gridPoint_exact_shift _ cert.tShift hShift, gridPoint_eq_tCenter_add]
    rw [add_sub_cancel_left]; unfold hR; dsimp only [dAbs, dNeg]
    by_cases hlt : m < cert.cIdx
    · simp only [Nat.blt_eq.mpr hlt, ite_true]; rw [nat_sub_eq, Nat.cast_mul, Nat.cast_sub hlt.le]
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (cert.hNum : ℝ) / ((2 ^ cert.tShift : Nat) : ℝ))]
      have hneg : (((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ) < 0 := by push_cast; linarith [show (m : ℝ) < cert.cIdx by exact_mod_cast hlt]
      rw [abs_of_neg hneg]; push_cast; ring
    · have hb : Nat.blt m cert.cIdx = false := Bool.eq_false_iff.mpr fun hc => hlt (Nat.blt_eq.mp hc)
      have hle : cert.cIdx ≤ m := Nat.le_of_not_lt hlt
      simp only [hb, Bool.false_eq_true, ite_false]; rw [nat_sub_eq, Nat.cast_mul, Nat.cast_sub hle]
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (cert.hNum : ℝ) / ((2 ^ cert.tShift : Nat) : ℝ))]
      have hnn : (0 : ℝ) ≤ (((m : ℤ) - (cert.cIdx : ℤ) : ℤ) : ℝ) := by push_cast; linarith [show (cert.cIdx : ℝ) ≤ m by exact_mod_cast hle]
      rw [abs_of_nonneg hnn]; push_cast; ring
  have hdAbsLe : dAbs ≤ maxDeltaIdx := by
    dsimp only [dAbs, dNeg, maxDeltaIdx]
    by_cases hlt : m < cert.cIdx
    · simp only [Nat.blt_eq.mpr hlt, ite_true]; rw [nat_sub_eq]
      exact (Nat.sub_le _ _).trans (le_max_left _ _)
    · have hb : Nat.blt m cert.cIdx = false := Bool.eq_false_iff.mpr fun hc => hlt (Nat.blt_eq.mp hc)
      simp only [hb, Bool.false_eq_true, ite_false]; rw [nat_sub_eq, nat_sub_eq, nat_sub_eq]
      exact (Nat.sub_le_sub_right (Nat.le_sub_one_of_lt hm) _).trans (le_max_right _ _)
  have hδLeMax : δMag96 ≤ maxDelta96 := by
    dsimp only [δMag96, maxDelta96]; simp only [nat_mul_eq, nat_shiftLeft_mul]; rw [nat_sub_eq]
    calc cert.hNum * 2 ^ (96 - cert.tShift) * dAbs = dAbs * cert.hNum * 2 ^ (96 - cert.tShift) := by ring
      _ ≤ maxDeltaIdx * cert.hNum * 2 ^ (96 - cert.tShift) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hdAbsLe)
  have htMLeEnd96 : tM96 ≤ tEnd96 := by
    rw [htM96Eq]; dsimp only [tEnd96, tEndNum]; simp only [nat_shiftLeft_mul, nat_add_eq, nat_mul_eq]; rw [nat_sub_eq, nat_sub_eq]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hm)) _)
  set duMag96 := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.add tp.tc96 tM96) 1) δMag96) 97
  set x96 := Nat.shiftRight (Nat.mul duMag96 tp.invUc96) tp.invUcShift
  have hduLeMax : duMag96 ≤ maxDu96 := by
    dsimp only [duMag96, maxDu96]; rw [htpTc]
    simp only [nat_shiftRight_div, nat_mul_eq, nat_add_eq]
    exact Nat.div_le_div_right (Nat.mul_le_mul (Nat.div_le_div_right (Nat.add_le_add_left htMLeEnd96 _)) hδLeMax)
  have hxLeMax : x96 ≤ maxX96 := by
    dsimp only [x96, maxX96]; rw [htpInv, htpSh]
    simp only [nat_shiftRight_div, nat_mul_eq]
    exact Nat.div_le_div_right (Nat.mul_le_mul_right _ hduLeMax)
  set umR : ℝ := 1 / 16 + (gridPoint cert m) ^ 2 / 4
  have hduErr : |((duMag96 : ℝ) / Q96R) - (|umR - ucR|)| ≤ 1 / Q96R := by
    have havg : ((Nat.shiftRight (Nat.add tp.tc96 tM96) 1 : Nat) : ℝ) / Q96R = (tCenter cert + gridPoint cert m) / 2 := by
      rw [nat_shiftRight_div, nat_add_eq, pow_one]
      have hev : (tp.tc96 + tM96) % 2 = 0 := by rw [htpTc, Nat.add_mod, htcEven, htM96Even]
      have h2 : ((tp.tc96 + tM96) / 2 : Nat) * 2 = tp.tc96 + tM96 := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hev)
      have hR : (((tp.tc96 + tM96) / 2 : Nat) : ℝ) * 2 = (tp.tc96 : ℝ) + (tM96 : ℝ) := by exact_mod_cast h2
      rw [htpTc] at hR
      have htcR : (tc96 : ℝ) = tCenter cert * Q96R := by rw [← htcEq, div_mul_cancel₀ _ Q96R_pos.ne']
      have htmR : (tM96 : ℝ) = gridPoint cert m * Q96R := by rw [← htM96R, div_mul_cancel₀ _ Q96R_pos.ne']
      rw [htcR, htmR] at hR
      rw [show (((tp.tc96 + tM96) / 2 : Nat) : ℝ) / Q96R = ((((tp.tc96 + tM96) / 2 : Nat) : ℝ) * 2) / (2 * Q96R) by ring, htpTc, hR,
        ← add_mul, mul_div_mul_right _ _ Q96R_pos.ne']
    have hdiffId : |umR - ucR| = ((tCenter cert + gridPoint cert m) / 2) * |gridPoint cert m - tCenter cert| / 2 := by
      dsimp only [umR, ucR]
      rw [show 1 / 16 + (gridPoint cert m) ^ 2 / 4 - (1 / 16 + (tCenter cert) ^ 2 / 4) =
        ((tCenter cert + gridPoint cert m) / 2) * (gridPoint cert m - tCenter cert) / 2 by ring,
        abs_div, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < (tCenter cert + gridPoint cert m) / 2),
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsh := abs_nat_shiftRight_sub_le (Nat.mul (Nat.shiftRight (Nat.add tp.tc96 tM96) 1) δMag96) 97
    have heq : (duMag96 : ℝ) / Q96R - |umR - ucR| =
        ((duMag96 : ℝ) - ((Nat.mul (Nat.shiftRight (Nat.add tp.tc96 tM96) 1) δMag96 : Nat) : ℝ) / ((2 ^ 97 : Nat) : ℝ)) / Q96R := by
      rw [hdiffId, ← havg, ← hδ96R, nat_mul_eq, Nat.cast_mul]
      have h97 : ((2 ^ 97 : Nat) : ℝ) = 2 * Q96R := two_mul_Q96R_eq_pow97
      rw [h97]; ring
    rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hsh Q96R_pos.le
  have huShiftB : 2 ^ (96 + uShift) ≤ uc96 ∧ uc96 < 2 ^ (97 + uShift) := by
    have hpos : 0 < Nat.shiftRight uc96 96 := by
      rw [nat_shiftRight_div]
      exact Nat.div_pos ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2499)).trans huc96Ge) (Nat.pow_pos (by decide : 0 < 2))
    have hlo := Nat.log2_self_le hpos.ne'
    have hhi := Nat.lt_log2_self (n := Nat.shiftRight uc96 96)
    rw [nat_shiftRight_div] at hlo hhi
    have huEq : uShift = (uc96 / 2 ^ 96).log2 := by dsimp only [uShift]; rw [nat_shiftRight_div]
    rw [← huEq] at hlo hhi
    have hlo' : 2 ^ uShift * 2 ^ 96 ≤ uc96 := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2))).mp hlo
    have hhi' : uc96 < 2 ^ (uShift + 1) * 2 ^ 96 := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))).mp hhi
    constructor
    · rw [pow_add, mul_comm]; exact hlo'
    · rw [show 97 + uShift = (uShift + 1) + 96 by ring, pow_add]; exact hhi'
  have hinvUcGe : 2 ^ 95 ≤ invUc96 := by
    dsimp only [invUc96]; rw [nat_shiftLeft_mul, one_mul]
    change 2 ^ 95 ≤ 2 ^ Nat.add 192 uShift / uc96
    rw [Nat.le_div_iff_mul_le hucPosN]
    calc 2 ^ 95 * uc96 ≤ 2 ^ 95 * 2 ^ (97 + uShift) := Nat.mul_le_mul_left _ huShiftB.2.le
      _ = 2 ^ (Nat.add 192 uShift) := by rw [← pow_add, nat_add_eq]; congr 1; ring
  have hdu96Le : duMag96 ≤ 2 ^ (96 + uShift) := by
    have h1 : duMag96 * 2 ^ 95 / 2 ^ (96 + uShift) ≤ 2 ^ 94 := by
      have hm : duMag96 * 2 ^ 95 ≤ duMag96 * invUc96 := Nat.mul_le_mul_left _ hinvUcGe
      have hd : duMag96 * 2 ^ 95 / 2 ^ (96 + uShift) ≤ x96 := by
        dsimp only [x96]; rw [htpInv, htpSh, nat_shiftRight_div, nat_mul_eq]
        exact Nat.div_le_div_right hm
      exact hd.trans (hxLeMax.trans hmaxXLe)
    have h2 : duMag96 * 2 ^ 95 < (2 ^ 94 + 1) * 2 ^ (96 + uShift) :=
      (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))).mp (Nat.lt_succ_of_le h1)
    have h3 : (2 ^ 94 + 1) * 2 ^ (96 + uShift) ≤ 2 ^ 95 * 2 ^ (96 + uShift) :=
      Nat.mul_le_mul_right _ (by decide)
    have h4 : duMag96 * 2 ^ 95 < 2 ^ (96 + uShift) * 2 ^ 95 := by rw [mul_comm (2 ^ (96 + uShift))]; exact h2.trans_le h3
    exact (Nat.lt_of_mul_lt_mul_right h4).le
  have hxDiff : |(if dNeg then -((x96 : ℝ) / Q96R) else (x96 : ℝ) / Q96R) - (umR - ucR) / ucR| ≤ 4 / Q96R := by
    have hxMag : |(x96 : ℝ) / Q96R - |umR - ucR| / ucR| ≤ 4 / Q96R := by
      have hsh := abs_nat_shiftRight_sub_le (Nat.mul duMag96 invUc96) invUcShift
      have hdiv := abs_nat_div_sub_le (Nat.shiftLeft 1 (Nat.add 192 uShift)) uc96 hucPosN
      have h1 : |(x96 : ℝ) / Q96R - (duMag96 : ℝ) * (invUc96 : ℝ) / ((2 ^ (192 + uShift) : Nat) : ℝ)| ≤ 1 / Q96R := by
        have hpow : ((2 ^ invUcShift : Nat) : ℝ) * Q96R = ((2 ^ (192 + uShift) : Nat) : ℝ) := by
          dsimp only [invUcShift]
          rw [nat_add_eq, Q96R_eq_pow96, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
          congr 1; ring
        have heq : (x96 : ℝ) / Q96R - (duMag96 : ℝ) * (invUc96 : ℝ) / ((2 ^ (192 + uShift) : Nat) : ℝ) =
            ((x96 : ℝ) - ((Nat.mul duMag96 invUc96 : Nat) : ℝ) / ((2 ^ invUcShift : Nat) : ℝ)) / Q96R := by
          rw [← hpow, nat_mul_eq, Nat.cast_mul, sub_div, div_div]
        rw [heq, abs_div, abs_of_pos Q96R_pos]
        have h1d := div_le_div_of_nonneg_right hsh Q96R_pos.le
        dsimp only [x96]; rw [htpInv, htpSh]; exact h1d
      have h2 : |(duMag96 : ℝ) * (invUc96 : ℝ) / ((2 ^ (192 + uShift) : Nat) : ℝ) - (duMag96 : ℝ) / (uc96 : ℝ)| ≤ 1 / Q96R := by
        have heq : (duMag96 : ℝ) * (invUc96 : ℝ) / ((2 ^ (192 + uShift) : Nat) : ℝ) - (duMag96 : ℝ) / (uc96 : ℝ) =
            ((duMag96 : ℝ) / ((2 ^ (192 + uShift) : Nat) : ℝ)) *
              ((invUc96 : ℝ) - ((Nat.shiftLeft 1 (Nat.add 192 uShift) : Nat) : ℝ) / (uc96 : ℝ)) := by
          rw [nat_shiftLeft_mul, one_mul, nat_add_eq]
          exact mul_div_sub_div_eq (Nat.cast_ne_zero.mpr (Nat.pow_pos (by decide : 0 < 2)).ne') (Nat.cast_ne_zero.mpr hucPosN.ne')
        rw [heq, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
        have hduFrac : (duMag96 : ℝ) / ((2 ^ (192 + uShift) : Nat) : ℝ) ≤ 1 / Q96R := by
          have hpow : ((2 ^ (192 + uShift) : Nat) : ℝ) = ((2 ^ (96 + uShift) : Nat) : ℝ) * Q96R := by
            rw [Q96R_eq_pow96, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]; congr 1; ring
          rw [hpow, div_mul_eq_div_div, div_le_div_iff_of_pos_right Q96R_pos,
            div_le_one (Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0 < 2)))]
          exact_mod_cast hdu96Le
        calc _ ≤ (1 / Q96R) * 1 := mul_le_mul hduFrac hdiv (abs_nonneg _) (div_nonneg zero_le_one Q96R_pos.le)
          _ = 1 / Q96R := mul_one _
      have h3 : |(duMag96 : ℝ) / (uc96 : ℝ) - |umR - ucR| / ucR| ≤ 2 / Q96R := by
        have heq1 : (duMag96 : ℝ) / (uc96 : ℝ) = ((duMag96 : ℝ) / Q96R) / ((uc96 : ℝ) / Q96R) :=
          (div_div_div_cancel_right₀ Q96R_pos.ne' (duMag96 : ℝ) (uc96 : ℝ)).symm
        rw [heq1]
        have huc96Ge2 : (2499 : ℝ) ≤ (uc96 : ℝ) / Q96R := by
          have h1 : ((2499 * 2 ^ 96 : Nat) : ℝ) ≤ (uc96 : ℝ) := by exact_mod_cast huc96Ge
          rw [Nat.cast_mul, Nat.cast_ofNat, hq96] at h1
          exact (le_div_iff₀ Q96R_pos).mpr h1
        have hA : |((duMag96 : ℝ) / Q96R) / ((uc96 : ℝ) / Q96R) - |umR - ucR| / ((uc96 : ℝ) / Q96R)| ≤ 1 / Q96R := by
          rw [← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < (uc96 : ℝ) / Q96R by linarith)]
          exact (div_le_self (abs_nonneg _) (by linarith)).trans hduErr
        have hB : |(|umR - ucR|) / ((uc96 : ℝ) / Q96R) - (|umR - ucR|) / ucR| ≤ 1 / Q96R := by
          have heq : |umR - ucR| / ((uc96 : ℝ) / Q96R) - |umR - ucR| / ucR =
              |umR - ucR| * (ucR - (uc96 : ℝ) / Q96R) / (((uc96 : ℝ) / Q96R) * ucR) :=
            div_sub_div_same_num (by linarith) (by linarith)
          have hdenPos : (0 : ℝ) < ((uc96 : ℝ) / Q96R) * ucR := mul_pos (div_pos (Nat.cast_pos.mpr hucPosN) Q96R_pos) (by linarith)
          rw [heq, abs_div, abs_mul, abs_abs, abs_sub_comm ucR ((uc96 : ℝ) / Q96R), abs_of_pos hdenPos]
          have hnumLe : |umR - ucR| ≤ ((uc96 : ℝ) / Q96R) * ucR := by
            have hduQ : (duMag96 : ℝ) / Q96R ≤ (uc96 : ℝ) / Q96R :=
              div_le_div_of_nonneg_right (by exact_mod_cast (hdu96Le.trans huShiftB.1)) Q96R_pos.le
            have hq : (1 : ℝ) / Q96R ≤ 1 := div_Q96R_le_of_le (by norm_num) (by norm_num)
            have : |umR - ucR| ≤ (uc96 : ℝ) / Q96R + 1 := by linarith [(abs_le.mp hduErr).1]
            nlinarith only [this, huc96Ge2, hucGe]
          calc _ ≤ (((uc96 : ℝ) / Q96R) * ucR) * (1 / Q96R) / (((uc96 : ℝ) / Q96R) * ucR) :=
                div_le_div_of_nonneg_right (mul_le_mul hnumLe hucErr (abs_nonneg _) hdenPos.le) hdenPos.le
            _ = 1 / Q96R := mul_div_cancel_left₀ (1 / Q96R) hdenPos.ne'
        exact (abs_sub_le (((duMag96 : ℝ) / Q96R) / ((uc96 : ℝ) / Q96R)) (|umR - ucR| / ((uc96 : ℝ) / Q96R)) (|umR - ucR| / ucR)).trans (by linarith only [hA, hB])
      exact ((abs_sub_le ((x96 : ℝ) / Q96R) ((duMag96 : ℝ) / (uc96 : ℝ)) (|umR - ucR| / ucR)).trans
        (add_le_add (abs_sub_le ((x96 : ℝ) / Q96R) ((duMag96 : ℝ) * (invUc96 : ℝ) / ((2 ^ (192 + uShift) : Nat) : ℝ)) ((duMag96 : ℝ) / (uc96 : ℝ))) le_rfl)).trans
        (by linarith only [h1, h2, h3])
    have hsignU : (if dNeg then -|umR - ucR| else |umR - ucR|) = umR - ucR := by
      dsimp only [dNeg, umR, ucR]
      by_cases hlt : m < cert.cIdx
      · simp only [Nat.blt_eq.mpr hlt, ite_true]
        have hle : gridPoint cert m ≤ tCenter cert := gridPoint_mono cert hlt.le
        have hsub : 1 / 16 + (gridPoint cert m) ^ 2 / 4 - (1 / 16 + (tCenter cert) ^ 2 / 4) ≤ 0 := by
          nlinarith only [htM100, htcGe100, hle]
        rw [abs_of_nonpos hsub, neg_neg]
      · have hb : Nat.blt m cert.cIdx = false := Bool.eq_false_iff.mpr fun hc => hlt (Nat.blt_eq.mp hc)
        simp only [hb, Bool.false_eq_true, ite_false]
        have hle : tCenter cert ≤ gridPoint cert m := gridPoint_mono cert (Nat.le_of_not_lt hlt)
        have hsub : 0 ≤ 1 / 16 + (gridPoint cert m) ^ 2 / 4 - (1 / 16 + (tCenter cert) ^ 2 / 4) := by
          nlinarith only [htM100, htcGe100, hle]
        rw [abs_of_nonneg hsub]
    rw [← hsignU]; cases hd : dNeg
    · simp only [Bool.false_eq_true, ite_false]; exact hxMag
    · simp only [ite_true, neg_div]
      rw [show -((x96 : ℝ) / Q96R) - -(|umR - ucR| / ucR) = -((x96 : ℝ) / Q96R - |umR - ucR| / ucR) by ring, abs_neg]
      exact hxMag
  set resM := log1pSigned96 dNeg x96
  have hlogMSpec : |signedQ96Val resM -
      Real.log (1 + if dNeg then -((x96 : ℝ) / Q96R) else (x96 : ℝ) / Q96R)| ≤
      (log1pSignedErr96 maxX96 : ℝ) / Q96R :=
    log1pSigned96_spec (xNeg := dNeg) hxLeMax hmaxXLe
  have hlogMErr : |signedQ96Val resM - Real.log (umR / ucR)| ≤
      ((log1pSignedErr96 maxX96 : ℝ) + 8) / Q96R := by
    have h1p : 1 + (umR - ucR) / ucR = umR / ucR := by rw [one_add_div (by linarith : ucR ≠ 0)]; ring
    have hxR : (x96 : ℝ) / Q96R ≤ 1 / 4 := by
      rw [div_le_div_iff₀ Q96R_pos (by norm_num : (0 : ℝ) < 4), one_mul]
      have h1 : (x96 : ℝ) ≤ (2 ^ 94 : ℝ) := by exact_mod_cast (hxLeMax.trans hmaxXLe)
      have hq : (4 : ℝ) * (2 ^ 94 : ℝ) = Q96R := four_mul_pow94_eq_Q96R
      linarith
    have haGe34 : 3 / 4 ≤ 1 + (if dNeg then -((x96 : ℝ) / Q96R) else (x96 : ℝ) / Q96R) := by
      cases hd : dNeg
      · simp only [Bool.false_eq_true, ite_false]; linarith [show (0 : ℝ) ≤ (x96 : ℝ) / Q96R by positivity]
      · simp only [ite_true]; linarith
    have haGe : 1 / 2 ≤ 1 + (if dNeg then -((x96 : ℝ) / Q96R) else (x96 : ℝ) / Q96R) := by linarith
    have hbGe : 1 / 2 ≤ 1 + (umR - ucR) / ucR := by
      have hq : (4 : ℝ) / Q96R ≤ 1 / 4 := div_Q96R_le_of_le (by norm_num) (by norm_num)
      linarith [(abs_le.mp hxDiff).2]
    have hlip := abs_log_sub_log_le_two haGe hbGe
    rw [show (1 + (if dNeg then -((x96 : ℝ) / Q96R) else (x96 : ℝ) / Q96R)) - (1 + (umR - ucR) / ucR) =
      (if dNeg then -((x96 : ℝ) / Q96R) else (x96 : ℝ) / Q96R) - (umR - ucR) / ucR by ring, h1p] at hlip
    have h2 : |Real.log (1 + (if dNeg then -((x96 : ℝ) / Q96R) else (x96 : ℝ) / Q96R)) - Real.log (umR / ucR)| ≤ 8 / Q96R := by
      linarith
    rw [add_div ((log1pSignedErr96 maxX96 : ℝ)) 8 Q96R]
    exact (abs_sub_le (signedQ96Val resM)
      (Real.log (1 + (if dNeg then -((x96 : ℝ) / Q96R) else (x96 : ℝ) / Q96R)))
      (Real.log (umR / ucR))).trans (add_le_add hlogMSpec h2)
  set logU96 := if resM.1 then Nat.sub tp.logUc96 resM.2 else Nat.add tp.logUc96 resM.2
  have hlogUErr : |(logU96 : ℝ) / Q96R - Real.log umR| ≤
      (cert.anchor.logU0.r : ℝ) / ((2 ^ 80 : Nat) : ℝ) +
        ((log1pSignedErr96 x0_96 : ℝ) + (log1pSignedErr96 maxX96 : ℝ) + 14) / Q96R ∧
      (5.5 : ℝ) ≤ (logU96 : ℝ) / Q96R ∧ (logU96 : ℝ) / Q96R ≤ 52 := by
    have humPos : 0 < umR := by dsimp only [umR]; nlinarith only [sq_nonneg (gridPoint cert m)]
    have hlogId : Real.log ucR + Real.log (umR / ucR) = Real.log umR := by
      rw [Real.log_div humPos.ne' (by linarith)]; ring
    have hcomb : |((tp.logUc96 : ℝ) / Q96R + signedQ96Val resM) - Real.log umR| ≤
        (cert.anchor.logU0.r : ℝ) / ((2 ^ 80 : Nat) : ℝ) +
          ((log1pSignedErr96 x0_96 : ℝ) + (log1pSignedErr96 maxX96 : ℝ) + 14) / Q96R := by
      rw [← hlogId]
      have hsp : (tp.logUc96 : ℝ) / Q96R + signedQ96Val resM - (Real.log ucR + Real.log (umR / ucR)) =
          ((tp.logUc96 : ℝ) / Q96R - Real.log ucR) + (signedQ96Val resM - Real.log (umR / ucR)) := by ring
      rw [hsp]
      have htri := (abs_add_le _ _).trans (add_le_add hlogUcErr hlogMErr)
      have hadd : ((log1pSignedErr96 x0_96 : ℝ) + 6) / Q96R + ((log1pSignedErr96 maxX96 : ℝ) + 8) / Q96R =
          ((log1pSignedErr96 x0_96 : ℝ) + (log1pSignedErr96 maxX96 : ℝ) + 14) / Q96R := by ring
      linarith
    have hlogUmGe : (7.5 : ℝ) ≤ Real.log umR := by
      have humGe : 2500 ≤ umR := by dsimp only [umR]; nlinarith only [htM100]
      exact (Real.le_log_iff_exp_le (by linarith)).mpr (exp_7_5_le_2500.trans humGe)
    have hlogUmLe : Real.log umR ≤ 50 := by
      have humLe : umR ≤ Real.exp 50 := by
        have h2 : umR ≤ 1 + (40000000000 : ℝ) ^ 2 / 4 := by
          dsimp only [umR]; nlinarith only [htM100, htMLe4e10]
        exact h2.trans maxU_le_exp_50
      exact (Real.log_le_log humPos humLe).trans (by rw [Real.log_exp])
    have htotErrSmall : (cert.anchor.logU0.r : ℝ) / ((2 ^ 80 : Nat) : ℝ) +
        ((log1pSignedErr96 x0_96 : ℝ) + (log1pSignedErr96 maxX96 : ℝ) + 14) / Q96R ≤ 1.5 := by
      have hr1 : (cert.anchor.logU0.r : ℝ) / ((2 ^ 80 : Nat) : ℝ) < 1 := by
        rw [div_lt_one (by positivity)]; exact_mod_cast hrLt
      have he1 := log1pSignedErr96_le hx0Le
      have he2 := log1pSignedErr96_le hmaxXLe
      have hq : (14 : ℝ) / Q96R ≤ 1 / 1000 := div_Q96R_le_of_le (by norm_num) (by norm_num)
      rw [add_div ((log1pSignedErr96 x0_96 : ℝ) + (log1pSignedErr96 maxX96 : ℝ)) 14 Q96R,
        add_div (log1pSignedErr96 x0_96 : ℝ) (log1pSignedErr96 maxX96 : ℝ) Q96R]
      linarith only [hr1, he1, he2, hq]
    have hsumGe : (5.5 : ℝ) ≤ (tp.logUc96 : ℝ) / Q96R + signedQ96Val resM := by linarith [(abs_le.mp hcomb).1]
    have hsumLe : (tp.logUc96 : ℝ) / Q96R + signedQ96Val resM ≤ 52 := by linarith [(abs_le.mp hcomb).2]
    have hcastEq : (logU96 : ℝ) / Q96R = (tp.logUc96 : ℝ) / Q96R + signedQ96Val resM := by
      dsimp only [logU96]
      cases hm1 : resM.1
      · simp only [Bool.false_eq_true, ite_false, signedQ96Val, hm1, nat_add_eq, Nat.cast_add, add_div]
      · simp only [ite_true, signedQ96Val, hm1] at hsumGe ⊢
        have hleR : (resM.2 : ℝ) ≤ (tp.logUc96 : ℝ) := by
          have : (resM.2 : ℝ) / Q96R ≤ (tp.logUc96 : ℝ) / Q96R := by linarith
          exact (div_le_div_iff_of_pos_right Q96R_pos).mp this
        have hleN : resM.2 ≤ tp.logUc96 := by exact_mod_cast hleR
        rw [nat_sub_eq, Nat.cast_sub hleN, sub_div]; ring
    rw [hcastEq]; exact ⟨hcomb, hsumGe, hsumLe⟩
  set mainPos := Nat.shiftRight (Nat.mul (Nat.shiftRight tM96 2) logU96) 96
  set subLin := Nat.shiftRight (Nat.mul (Nat.shiftRight tM96 1) onePlusLogPi96N) 96
  have hθDef : θ96 = Nat.sub (Nat.sub mainPos subLin) tp.tailMag96 :=
    evalThetaFast96_eq tp dNeg δMag96
  have htMDiv4 : ((Nat.shiftRight tM96 2 : Nat) : ℝ) / Q96R = gridPoint cert m / 4 := by
    have hd4 : tM96 % 4 = 0 := by
      rw [htM96Eq, nat_shiftLeft_mul, nat_sub_eq,
        show 96 - cert.tShift = (94 - cert.tShift) + 2 by clear * - hShift; omega,
        pow_add, ← mul_assoc]; exact Nat.mul_mod_left _ 4
    rw [nat_shiftRight_div, show (2 ^ 2 : Nat) = 4 by rfl, ← htM96R]
    have h4 : (tM96 / 4 : Nat) * 4 = tM96 := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hd4)
    have hR : ((tM96 / 4 : Nat) : ℝ) * 4 = (tM96 : ℝ) := by exact_mod_cast h4
    rw [show ((tM96 / 4 : Nat) : ℝ) / Q96R = (((tM96 / 4 : Nat) : ℝ) * 4) / Q96R / 4 by ring, hR]
  have htMDiv2 : ((Nat.shiftRight tM96 1 : Nat) : ℝ) / Q96R = gridPoint cert m / 2 := by
    rw [nat_shiftRight_div, pow_one, ← htM96R]
    have h2 : (tM96 / 2 : Nat) * 2 = tM96 := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero htM96Even)
    have hR : ((tM96 / 2 : Nat) : ℝ) * 2 = (tM96 : ℝ) := by exact_mod_cast h2
    rw [show ((tM96 / 2 : Nat) : ℝ) / Q96R = (((tM96 / 2 : Nat) : ℝ) * 2) / Q96R / 2 by ring, hR]
  have hmainErr : |(mainPos : ℝ) / Q96R - gridPoint cert m / 4 * Real.log umR| ≤
      1 / Q96R + (gridPoint cert m / 4) * ((cert.anchor.logU0.r : ℝ) / ((2 ^ 80 : Nat) : ℝ) +
        ((log1pSignedErr96 x0_96 : ℝ) + (log1pSignedErr96 maxX96 : ℝ) + 14) / Q96R) := by
    have hs := abs_nat_shiftRight_sub_le (Nat.mul (Nat.shiftRight tM96 2) logU96) 96
    rw [hq96] at hs
    have hA : |(mainPos : ℝ) / Q96R - (gridPoint cert m / 4) * ((logU96 : ℝ) / Q96R)| ≤ 1 / Q96R := by
      have heq : (mainPos : ℝ) / Q96R - (gridPoint cert m / 4) * ((logU96 : ℝ) / Q96R) =
          ((mainPos : ℝ) - ((Nat.mul (Nat.shiftRight tM96 2) logU96 : Nat) : ℝ) / Q96R) / Q96R := by
        rw [← htMDiv4, nat_mul_eq, Nat.cast_mul]; ring
      rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hs Q96R_pos.le
    have hB : |(gridPoint cert m / 4) * ((logU96 : ℝ) / Q96R) - gridPoint cert m / 4 * Real.log umR| ≤
        (gridPoint cert m / 4) * ((cert.anchor.logU0.r : ℝ) / ((2 ^ 80 : Nat) : ℝ) +
          ((log1pSignedErr96 x0_96 : ℝ) + (log1pSignedErr96 maxX96 : ℝ) + 14) / Q96R) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ gridPoint cert m / 4)]
      exact mul_le_mul_of_nonneg_left hlogUErr.1 (by linarith)
    exact (abs_sub_le ((mainPos : ℝ) / Q96R) ((gridPoint cert m / 4) * ((logU96 : ℝ) / Q96R)) (gridPoint cert m / 4 * Real.log umR)).trans (by linarith only [hA, hB])
  have hsubLinErr : |(subLin : ℝ) / Q96R - gridPoint cert m / 2 * (1 + Real.log Real.pi)| ≤ 1 / Q48R := by
    have hs := abs_nat_shiftRight_sub_le (Nat.mul (Nat.shiftRight tM96 1) onePlusLogPi96N) 96
    rw [hq96] at hs
    have hA : |(subLin : ℝ) / Q96R - (gridPoint cert m / 2) * ((onePlusLogPi96N : ℝ) / Q96R)| ≤ 1 / Q96R := by
      have heq : (subLin : ℝ) / Q96R - (gridPoint cert m / 2) * ((onePlusLogPi96N : ℝ) / Q96R) =
          ((subLin : ℝ) - ((Nat.mul (Nat.shiftRight tM96 1) onePlusLogPi96N : Nat) : ℝ) / Q96R) / Q96R := by
        rw [← htMDiv2, nat_mul_eq, Nat.cast_mul]; ring
      rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hs Q96R_pos.le
    have hB : |(gridPoint cert m / 2) * ((onePlusLogPi96N : ℝ) / Q96R) - gridPoint cert m / 2 * (1 + Real.log Real.pi)| ≤
        20000000000 / Q96R := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ gridPoint cert m / 2)]
      calc _ ≤ 20000000000 * (1 / Q96R) := mul_le_mul (by linarith) verifiedQ96Consts.onePlusLogPi (abs_nonneg _) (by norm_num)
        _ = 20000000000 / Q96R := by ring
    have hq : (1 : ℝ) / Q96R + 20000000000 / Q96R ≤ 1 / Q48R := by
      rw [← add_div]; exact div_Q96R_le_div_Q48R (by norm_num) (by norm_num)
    exact (abs_sub_le ((subLin : ℝ) / Q96R) ((gridPoint cert m / 2) * ((onePlusLogPi96N : ℝ) / Q96R))
      (gridPoint cert m / 2 * (1 + Real.log Real.pi))).trans (by linarith only [hA, hB, hq])
  have hnoUnder : subLin + tp.tailMag96 ≤ mainPos := by
    have hpiLog : Real.log Real.pi ≤ 1.16 := log_pi_le_1_16
    have hmainLo : gridPoint cert m * 1.37 ≤ (mainPos : ℝ) / Q96R := by
      have hs := (nat_shiftRight_bounds (Nat.mul (Nat.shiftRight tM96 2) logU96) 96).2
      rw [hq96] at hs
      have h1 : (gridPoint cert m / 4) * ((logU96 : ℝ) / Q96R) - 1 / Q96R ≤ (mainPos : ℝ) / Q96R := by
        have heq : (gridPoint cert m / 4) * ((logU96 : ℝ) / Q96R) = ((Nat.mul (Nat.shiftRight tM96 2) logU96 : Nat) : ℝ) / Q96R / Q96R := by
          rw [← htMDiv4, nat_mul_eq, Nat.cast_mul]; ring
        rw [heq]; have := div_le_div_of_nonneg_right hs.le Q96R_pos.le; rw [add_div] at this; linarith
      have hq : (1 : ℝ) / Q96R ≤ 0.5 := div_Q96R_le_of_le (by norm_num) (by norm_num)
      nlinarith only [h1, hlogUErr.2.1, htM100, hq]
    have hsubHi : (subLin : ℝ) / Q96R ≤ gridPoint cert m * 1.09 + 1 := by
      have hq : (1 : ℝ) / Q48R ≤ 1 := div_Q48R_le_of_le (by norm_num) (by norm_num)
      nlinarith only [(abs_le.mp hsubLinErr).2, hpiLog, htM100, hq]
    have hleR : ((subLin + tp.tailMag96 : Nat) : ℝ) / Q96R ≤ (mainPos : ℝ) / Q96R := by
      rw [Nat.cast_add, add_div]; nlinarith only [hmainLo, hsubHi, htailLe2, htM100]
    exact_mod_cast (div_le_div_iff_of_pos_right Q96R_pos).mp hleR
  have hθCast : (θ96 : ℝ) / Q96R = (mainPos : ℝ) / Q96R - (subLin : ℝ) / Q96R - (tp.tailMag96 : ℝ) / Q96R := by
    have hsub1 : subLin ≤ mainPos := le_trans (Nat.le_add_right _ _) hnoUnder
    have hsub2 : tp.tailMag96 ≤ mainPos - subLin := Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hnoUnder)
    rw [hθDef, nat_sub_eq, nat_sub_eq, Nat.cast_sub hsub2, Nat.cast_sub hsub1]; ring
  have hθLe137 : θ96 ≤ 2 ^ 137 := by
    have h1 : (mainPos : ℝ) / Q96R ≤ (gridPoint cert m / 4) * 52 := by
      have hs := (nat_shiftRight_bounds (Nat.mul (Nat.shiftRight tM96 2) logU96) 96).1
      rw [hq96] at hs
      have hA : (mainPos : ℝ) / Q96R ≤ (gridPoint cert m / 4) * ((logU96 : ℝ) / Q96R) := by
        have heq : ((Nat.mul (Nat.shiftRight tM96 2) logU96 : Nat) : ℝ) / Q96R / Q96R =
            (gridPoint cert m / 4) * ((logU96 : ℝ) / Q96R) := by
          rw [← htMDiv4, nat_mul_eq, Nat.cast_mul]; ring
        rw [← heq]; exact div_le_div_of_nonneg_right hs Q96R_pos.le
      exact hA.trans (mul_le_mul_of_nonneg_left hlogUErr.2.2 (by linarith))
    have h2 : (θ96 : ℝ) ≤ (2 ^ 137 : Nat) := by
      have hle : θ96 ≤ mainPos := by
        rw [hθDef, nat_sub_eq, nat_sub_eq]; exact (Nat.sub_le _ _).trans (Nat.sub_le _ _)
      have h3 : (mainPos : ℝ) ≤ 40000000000 / 4 * 52 * Q96R := by
        have : (mainPos : ℝ) / Q96R ≤ 40000000000 / 4 * 52 := by linarith
        exact (div_le_iff₀ Q96R_pos).mp this
      have h4 : (40000000000 / 4 * 52 : ℝ) * Q96R ≤ ((2 ^ 137 : Nat) : ℝ) := maxTheta_mul_Q96R_le_pow137
      have hleR : (θ96 : ℝ) ≤ (mainPos : ℝ) := by exact_mod_cast hle
      exact (hleR.trans h3).trans h4
    exact_mod_cast h2
  refine ⟨hθLe137, ?_⟩
  rw [thetaApprox_eq_main_sub_constTail (by linarith), hθCast]
  have hsp : (mainPos : ℝ) / Q96R - (subLin : ℝ) / Q96R - (tp.tailMag96 : ℝ) / Q96R -
      (gridPoint cert m / 4 * Real.log umR - gridPoint cert m / 2 * (1 + Real.log Real.pi) - constTail (gridPoint cert m)) =
      ((mainPos : ℝ) / Q96R - gridPoint cert m / 4 * Real.log umR) -
      ((subLin : ℝ) / Q96R - gridPoint cert m / 2 * (1 + Real.log Real.pi)) -
      ((tp.tailMag96 : ℝ) / Q96R - constTail (tCenter cert)) +
      (constTail (gridPoint cert m) - constTail (tCenter cert)) := by ring
  rw [hsp]
  have hlipCmp : |constTail (gridPoint cert m) - constTail (tCenter cert)| + 2 / Q48R + 1 / Q48R ≤
      ((Nat.add (Nat.div (Nat.shiftLeft (Nat.mul 2 maxDeltaInt) 48) (Nat.mul t0Int t0Int)) 4 : Nat) : ℝ) / Q48R := by
    have ht0IntLe : (t0Int : ℝ) ≤ gridPoint cert 0 := by
      unfold gridPoint; simp only [zero_mul, add_zero]; dsimp only [t0Int]
      rw [nat_shiftRight_div, le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self _ _
    have hΔGt : |gridPoint cert m - tCenter cert| ≤ (maxDeltaInt : ℝ) := by
      rw [← hδ96R]
      have h1 : (maxDelta96 : ℝ) / Q96R < (maxDeltaInt : ℝ) := by
        dsimp only [maxDelta96, maxDeltaInt]
        rw [gridPoint_exact_shift _ cert.tShift hShift, nat_add_eq, nat_shiftRight_div, nat_mul_eq]
        rw [div_lt_iff₀ (Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0 < 2)))]
        have hlt := Nat.lt_mul_div_succ (maxDeltaIdx * cert.hNum) (Nat.pow_pos (n := cert.tShift) (by decide : 0 < 2))
        rw [mul_comm (2 ^ cert.tShift)] at hlt; exact_mod_cast hlt
      exact (div_le_div_of_nonneg_right (by exact_mod_cast hδLeMax) Q96R_pos.le).trans h1.le
    have hct := constTail_lip (t0 := (t0Int : ℝ)) (t := gridPoint cert m) (tc := tCenter cert)
      (Δ := (maxDeltaInt : ℝ)) (by exact_mod_cast ht0IntGe) (ht0IntLe.trans (gridPoint_mono cert (Nat.zero_le _)))
      (ht0IntLe.trans (gridPoint_mono cert (Nat.zero_le _)))
      (by exact_mod_cast (show 1 ≤ maxDeltaInt by dsimp only [maxDeltaInt]; rw [nat_add_eq]; exact Nat.le_add_left 1 _)) hΔGt
    have ht0Pos : 0 < t0Int := lt_of_lt_of_le (by decide) ht0IntGe
    have hd := abs_nat_div_sub_le (Nat.shiftLeft (Nat.mul 2 maxDeltaInt) 48) (Nat.mul t0Int t0Int) (by rw [nat_mul_eq]; exact Nat.mul_pos ht0Pos ht0Pos)
    have hlo : 2 * (maxDeltaInt : ℝ) / (t0Int : ℝ) ^ 2 - 1 / Q48R ≤
        ((Nat.div (Nat.shiftLeft (Nat.mul 2 maxDeltaInt) 48) (Nat.mul t0Int t0Int) : Nat) : ℝ) / Q48R := by
      have h1 := (abs_le.mp hd).1
      have heq : ((Nat.shiftLeft (Nat.mul 2 maxDeltaInt) 48 : Nat) : ℝ) / ((Nat.mul t0Int t0Int : Nat) : ℝ) / Q48R =
          2 * (maxDeltaInt : ℝ) / (t0Int : ℝ) ^ 2 := by
        rw [nat_shiftLeft_mul, nat_mul_eq, nat_mul_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_pow, show ((2 : Nat) : ℝ) = 2 from Nat.cast_ofNat, ← Q48R_eq_pow48,
          div_right_comm, mul_div_cancel_right₀ _ Q48R_pos.ne', sq]
      have h2 := div_le_div_of_nonneg_right (show ((Nat.shiftLeft (Nat.mul 2 maxDeltaInt) 48 : Nat) : ℝ) /
        ((Nat.mul t0Int t0Int : Nat) : ℝ) - 1 ≤ (Nat.div (Nat.shiftLeft (Nat.mul 2 maxDeltaInt) 48) (Nat.mul t0Int t0Int) : ℝ) by
          change _ ≤ ((Nat.shiftLeft (Nat.mul 2 maxDeltaInt) 48 / Nat.mul t0Int t0Int : Nat) : ℝ)
          linarith only [h1]) Q48R_pos.le
      rw [sub_div, heq] at h2; exact h2
    rw [nat_add_eq, Nat.cast_add, add_div, show ((4 : Nat) : ℝ) = 4 from Nat.cast_ofNat]
    linarith only [hct, hlo]
  have hancCmp : (gridPoint cert m / 4) * ((cert.anchor.logU0.r : ℝ) / ((2 ^ 80 : Nat) : ℝ)) ≤
      ((Nat.add (Nat.shiftRight (Nat.mul cert.anchor.logU0.r tEndInt) 34) 16 : Nat) : ℝ) / Q48R := by
    have hsh := (nat_shiftRight_bounds (Nat.mul cert.anchor.logU0.r tEndInt) 34).2
    have h1 : (gridPoint cert m / 4) * ((cert.anchor.logU0.r : ℝ) / ((2 ^ 80 : Nat) : ℝ)) ≤
        ((cert.anchor.logU0.r : ℝ) * (tEndInt : ℝ)) / ((2 ^ 34 : Nat) : ℝ) / Q48R := by
      have hpow : ((2 ^ 34 : Nat) : ℝ) * Q48R = 4 * ((2 ^ 80 : Nat) : ℝ) := by
        rw [Q48R_eq_pow48, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add,
          show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add]
      rw [div_div, hpow]
      have : (gridPoint cert m / 4) * ((cert.anchor.logU0.r : ℝ) / ((2 ^ 80 : Nat) : ℝ)) =
          (cert.anchor.logU0.r : ℝ) * gridPoint cert m / (4 * ((2 ^ 80 : Nat) : ℝ)) := by ring
      rw [this]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htMLtInt.le (Nat.cast_nonneg _)) (by norm_num)
    rw [nat_mul_eq, Nat.cast_mul] at hsh
    have h2 := div_le_div_of_nonneg_right hsh.le Q48R_pos.le
    have hq16 : (1 : ℝ) / Q48R ≤ 16 / Q48R := div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
    rw [nat_add_eq, nat_mul_eq, Nat.cast_add, add_div, show ((16 : Nat) : ℝ) = 16 from Nat.cast_ofNat]
    rw [add_div] at h2; linarith only [h1, h2, hq16]
  have hlogCmp : 1 / Q96R + (gridPoint cert m / 4) *
        (((log1pSignedErr96 x0_96 : ℝ) + (log1pSignedErr96 maxX96 : ℝ) + 14) / Q96R) ≤
      ((Nat.add (Nat.shiftRight (Nat.mul (Nat.add (Nat.add (log1pSignedErr96 x0_96) (log1pSignedErr96 maxX96)) 32) tEndInt) 50) 32 : Nat) : ℝ) / Q48R := by
    set lSum := Nat.add (Nat.add (log1pSignedErr96 x0_96) (log1pSignedErr96 maxX96)) 32
    have hsh := (nat_shiftRight_bounds (Nat.mul lSum tEndInt) 50).2
    have h1 : (gridPoint cert m / 4) * (((log1pSignedErr96 x0_96 : ℝ) + (log1pSignedErr96 maxX96 : ℝ) + 14) / Q96R) ≤
        ((lSum : ℝ) * (tEndInt : ℝ)) / ((2 ^ 50 : Nat) : ℝ) / Q48R := by
      have hpow : ((2 ^ 50 : Nat) : ℝ) * Q48R = 4 * Q96R := by
        rw [Q48R_eq_pow48, Q96R_eq_pow96, Nat.cast_pow, Nat.cast_ofNat, ← pow_add,
          show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add]
      rw [div_div, hpow]
      have heq : (gridPoint cert m / 4) * (((log1pSignedErr96 x0_96 : ℝ) + (log1pSignedErr96 maxX96 : ℝ) + 14) / Q96R) =
          ((log1pSignedErr96 x0_96 : ℝ) + (log1pSignedErr96 maxX96 : ℝ) + 14) * gridPoint cert m / (4 * Q96R) := by ring
      rw [heq]; refine div_le_div_of_nonneg_right ?_ (mul_pos (by norm_num) Q96R_pos).le
      have hl : (log1pSignedErr96 x0_96 : ℝ) + (log1pSignedErr96 maxX96 : ℝ) + 14 ≤ (lSum : ℝ) := by
        dsimp only [lSum]; simp only [nat_add_eq, Nat.cast_add]; norm_num
      exact mul_le_mul hl htMLtInt.le (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) (log1pSignedErr96 x0_96), Nat.cast_nonneg (α := ℝ) (log1pSignedErr96 maxX96)])
    rw [nat_mul_eq, Nat.cast_mul] at hsh
    have h2 := div_le_div_of_nonneg_right hsh.le Q48R_pos.le
    have hq : (1 : ℝ) / Q96R ≤ 1 / Q48R := div_Q96R_le_div_Q48R (by norm_num) (by norm_num)
    have hq32 : (2 : ℝ) / Q48R ≤ 32 / Q48R := div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
    change _ ≤ ((Nat.add (Nat.shiftRight (Nat.mul lSum tEndInt) 50) 32 : Nat) : ℝ) / Q48R
    rw [nat_add_eq, nat_mul_eq, Nat.cast_add, add_div, show ((32 : Nat) : ℝ) = 32 from Nat.cast_ofNat]
    rw [add_div] at h2; linarith only [h1, h2, hq, hq32]
  have htpErr : (tp.thetaErr48 : ℝ) / Q48R =
      ((Nat.add (Nat.div (Nat.shiftLeft (Nat.mul 2 maxDeltaInt) 48) (Nat.mul t0Int t0Int)) 4 : Nat) : ℝ) / Q48R +
      ((Nat.add (Nat.div (Nat.shiftLeft 12 48) (Nat.mul (Nat.mul t0Int t0Int) (Nat.mul t0Int t0Int))) 2 : Nat) : ℝ) / Q48R +
      ((Nat.add (Nat.shiftRight (Nat.mul cert.anchor.logU0.r tEndInt) 34) 16 : Nat) : ℝ) / Q48R +
      ((Nat.add (Nat.shiftRight (Nat.mul (Nat.add (Nat.add (log1pSignedErr96 x0_96) (log1pSignedErr96 maxX96)) 32) tEndInt) 50) 32 : Nat) : ℝ) / Q48R := by
    have hsplit : ∀ a b c d : Nat, ((Nat.add (Nat.add (Nat.add a b) c) d : Nat) : ℝ) / Q48R =
        (a : ℝ) / Q48R + (b : ℝ) / Q48R + (c : ℝ) / Q48R + (d : ℝ) / Q48R := by
      intro a b c d; simp only [nat_add_eq, Nat.cast_add, add_div]
    rw [htpErrEq]; exact hsplit _ _ _ _
  rw [htpErr]
  refine ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)).trans ?_
  have ht4nn : (0 : ℝ) ≤ ((Nat.add (Nat.div (Nat.shiftLeft 12 48) (Nat.mul (Nat.mul t0Int t0Int) (Nat.mul t0Int t0Int))) 2 : Nat) : ℝ) / Q48R :=
    div_nonneg (Nat.cast_nonneg _) Q48R_pos.le
  linarith only [hmainErr, hsubLinErr, htailErr, hlipCmp, hancCmp, hlogCmp, ht4nn]

theorem buildWindowThetaPlan_spec {cert : OSWindowCert} {tp : WindowThetaPlan}
    (hValid : cert.anchor.Valid) (hShift : cert.tShift ≤ 80)
    (_hM1 : 1 ≤ cert.M) (hcIdx : cert.cIdx < cert.M)
    (h : buildWindowThetaPlan cert = some tp) :
    ThetaPlanValid cert tp := by
  obtain ⟨u0Val, hu0Pos, hu0E, hlogU0E⟩ := hValid.hAnchor
  have hrLt : cert.anchor.logU0.r < 2 ^ 80 := hValid.hLogRad
  obtain ⟨⟨hu0cPos, hu0r0, hlogU0cPos, hucNe0, htcNumNe0⟩, hx0Le,
    ⟨ht0IntGe, htEndIntLe, hmaxXLe⟩, htpTc, htpUc, htpInv, htpSh, htpLog, htpTNeg, htpTail, htpErrEq⟩ :=
    buildWindowThetaPlan_destruct h
  set tcNum := Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)
  set tc96 := Nat.shiftLeft tcNum (Nat.sub 96 cert.tShift)
  set t2_96 := Nat.shiftRight tc96 1
  set uc96 := Nat.add (Nat.shiftLeft 1 92) (Nat.shiftRight (Nat.mul t2_96 t2_96) 96)
  set u0_96 := Nat.shiftLeft cert.anchor.u0.c.toNat 16
  set x0Neg := Nat.blt uc96 u0_96
  set du0 := if x0Neg then Nat.sub u0_96 uc96 else Nat.sub uc96 u0_96
  set x0_96 := Nat.div (Nat.shiftLeft du0 96) u0_96
  set logU0_96 := Nat.shiftLeft cert.anchor.logU0.c.toNat 16
  set t0Int := Nat.shiftRight cert.t0Num cert.tShift
  set tEndNum := Nat.add cert.t0Num (Nat.mul (Nat.sub cert.M 1) cert.hNum)
  set tEnd96 := Nat.shiftLeft tEndNum (Nat.sub 96 cert.tShift)
  set tEndInt := Nat.add (Nat.shiftRight tEndNum cert.tShift) 1
  set maxDeltaIdx := max cert.cIdx (Nat.sub (Nat.sub cert.M 1) cert.cIdx)
  set maxDelta96 := Nat.shiftLeft (Nat.mul maxDeltaIdx cert.hNum) (Nat.sub 96 cert.tShift)
  set maxDeltaInt := Nat.add (Nat.shiftRight (Nat.mul maxDeltaIdx cert.hNum) cert.tShift) 1
  set maxDu96 := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.add tc96 tEnd96) 1) maxDelta96) 97
  set uShift := Nat.log2 (Nat.shiftRight uc96 96)
  set invUcShift := Nat.add 96 uShift
  set invUc96 := Nat.div (Nat.shiftLeft 1 (Nat.add 192 uShift)) uc96
  set maxX96 := Nat.shiftRight (Nat.mul maxDu96 invUc96) invUcShift
  have hucPosN : 0 < uc96 := Nat.pos_of_ne_zero hucNe0
  have htcNumPos : 0 < tcNum := Nat.pos_of_ne_zero htcNumNe0
  -- Exact grid bounds: `100 ≤ t0 ≤ tc ≤ tEnd ≤ 40000000000`
  have ht0Ge100 : 100 ≤ gridPoint cert 0 := by
    unfold gridPoint; simp only [zero_mul, add_zero]
    have h1 : (t0Int : ℝ) ≤ (cert.t0Num : ℝ) / ((2 ^ cert.tShift : Nat) : ℝ) := by
      dsimp only [t0Int]; rw [nat_shiftRight_div, le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self cert.t0Num (2 ^ cert.tShift)
    have h2 : (100 : ℝ) ≤ (t0Int : ℝ) := by exact_mod_cast ht0IntGe
    linarith
  have htEndLtInt : gridPoint cert (cert.M - 1) < (tEndInt : ℝ) := by
    unfold gridPoint; dsimp only [tEndInt, tEndNum]; rw [nat_add_eq, nat_shiftRight_div, nat_add_eq, nat_mul_eq, nat_sub_eq]
    rw [div_lt_iff₀ (by positivity)]
    have hlt := Nat.lt_mul_div_succ (cert.t0Num + (cert.M - 1) * cert.hNum) (by positivity : 0 < 2 ^ cert.tShift)
    rw [mul_comm (2 ^ cert.tShift)] at hlt; exact_mod_cast hlt
  have htEndLe : gridPoint cert (cert.M - 1) ≤ 40000000000 := by
    have : (tEndInt : ℝ) ≤ 40000000000 := by exact_mod_cast htEndIntLe
    linarith
  have htcEq : (tc96 : ℝ) / Q96R = tCenter cert := by
    simpa [tc96, tcNum, tCenter, gridPoint, nat_add_eq, nat_mul_eq] using gridPoint_exact_shift tcNum cert.tShift hShift
  have htcEven : tc96 % 2 = 0 := by
    dsimp only [tc96]; rw [nat_shiftLeft_mul, nat_sub_eq,
      show 96 - cert.tShift = (95 - cert.tShift) + 1 by clear * - hShift; omega,
      pow_succ, ← mul_assoc]; exact Nat.mul_mod_left _ 2
  have htcGe100 : 100 ≤ tCenter cert := ht0Ge100.trans (gridPoint_mono cert (Nat.zero_le _))
  have htcLeEnd : tCenter cert ≤ gridPoint cert (cert.M - 1) := gridPoint_mono cert (Nat.le_sub_one_of_lt hcIdx)
  have ht2Eq : (t2_96 : ℝ) / Q96R = tCenter cert / 2 := by
    dsimp only [t2_96]; rw [nat_shiftRight_div, ← htcEq]
    have hev : (tc96 / 2 : Nat) * 2 = tc96 := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero htcEven)
    have hR : ((tc96 / 2 : Nat) : ℝ) * 2 = (tc96 : ℝ) := by exact_mod_cast hev
    linarith [show ((tc96 / 2 : Nat) : ℝ) / Q96R = (((tc96 / 2 : Nat) : ℝ) * 2 / Q96R) / 2 by ring]
  -- `uc96 / Q96R ≈ u_c = 1/16 + tc^2/4` within `1 / Q96R`!
  set ucR : ℝ := 1 / 16 + (tCenter cert) ^ 2 / 4
  have hucGe : 2500 ≤ ucR := by dsimp only [ucR]; nlinarith only [htcGe100]
  have hucErr : |(uc96 : ℝ) / Q96R - ucR| ≤ 1 / Q96R := by
    have hb := abs_nat_shiftRight_sub_le (Nat.mul t2_96 t2_96) 96
    have hq : ((2 ^ 96 : Nat) : ℝ) = Q96R := rfl; rw [hq] at hb
    have h16 : ((Nat.shiftLeft 1 92 : Nat) : ℝ) / Q96R = 1 / 16 := pow92_div_Q96R
    have hsq : ((Nat.mul t2_96 t2_96 : Nat) : ℝ) / Q96R / Q96R = (tCenter cert) ^ 2 / 4 := by
      rw [nat_mul_eq, Nat.cast_mul]
      have : (t2_96 : ℝ) / Q96R * ((t2_96 : ℝ) / Q96R) = (tCenter cert / 2) * (tCenter cert / 2) := by rw [ht2Eq]
      linarith [show (t2_96 : ℝ) * (t2_96 : ℝ) / Q96R / Q96R = (t2_96 : ℝ) / Q96R * ((t2_96 : ℝ) / Q96R) by ring,
        show (tCenter cert / 2) * (tCenter cert / 2) = (tCenter cert) ^ 2 / 4 by ring]
    have hcast : (uc96 : ℝ) / Q96R - ucR =
        (((Nat.shiftRight (Nat.mul t2_96 t2_96) 96 : Nat) : ℝ) - ((Nat.mul t2_96 t2_96 : Nat) : ℝ) / Q96R) / Q96R := by
      dsimp only [uc96, ucR]; rw [nat_add_eq, Nat.cast_add, add_div, h16, ← hsq]; ring
    rw [hcast, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hb Q96R_pos.le
  have huc96Ge : 2499 * 2 ^ 96 ≤ uc96 := by
    have hq : (1 : ℝ) / Q96R ≤ 1 := div_Q96R_le_of_le (by norm_num) (by norm_num)
    have h1 : (2499 : ℝ) ≤ (uc96 : ℝ) / Q96R := by linarith [(abs_le.mp hucErr).1]
    have h2 : (2499 : ℝ) * Q96R ≤ (uc96 : ℝ) := (le_div_iff₀ Q96R_pos).mp h1
    unfold Q96R at h2; exact_mod_cast h2
  -- Exact anchor `u0Val = u0_96 / Q96R` and `logUc96` bound!
  have hu0Eq : u0Val = (u0_96 : ℝ) / Q96R := by
    unfold F80.Encloses at hu0E; rw [hu0r0] at hu0E; simp only [Nat.cast_zero, zero_div] at hu0E
    have heq : u0Val = (cert.anchor.u0.c : ℝ) / ((2 ^ 80 : Nat) : ℝ) :=
      sub_eq_zero.mp (abs_nonpos_iff.mp hu0E)
    rw [heq]; dsimp only [u0_96]
    have hnat : (cert.anchor.u0.c.toNat : ℝ) = (cert.anchor.u0.c : ℝ) := by
      have : (cert.anchor.u0.c.toNat : Int) = cert.anchor.u0.c := Int.toNat_of_nonneg hu0cPos.le
      exact_mod_cast this
    rw [nat_shiftLeft_mul, Nat.cast_mul, hnat, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      Q96R_eq_pow96, show (96 : Nat) = 80 + 16 by rfl, pow_add,
      mul_div_mul_right _ _ (by positivity)]
  have hu0_96Pos : 0 < u0_96 := by
    dsimp only [u0_96]; rw [nat_shiftLeft_mul]
    have h1 : 0 < cert.anchor.u0.c.toNat := by clear * - hu0cPos; omega
    exact Nat.mul_pos h1 (by positivity)
  have hx0Diff : |((if x0Neg then -((x0_96 : ℝ) / Q96R) else (x0_96 : ℝ) / Q96R)) - (ucR - u0Val) / u0Val| ≤ 3 / Q96R := by
    have hdiv := abs_nat_div_sub_le (Nat.shiftLeft du0 96) u0_96 hu0_96Pos
    have h1 : |(x0_96 : ℝ) / Q96R - (du0 : ℝ) / (u0_96 : ℝ)| ≤ 1 / Q96R := by
      have heq : (x0_96 : ℝ) / Q96R - (du0 : ℝ) / (u0_96 : ℝ) =
          ((x0_96 : ℝ) - ((Nat.shiftLeft du0 96 : Nat) : ℝ) / (u0_96 : ℝ)) / Q96R := by
        rw [nat_shiftLeft_mul, Nat.cast_mul, show ((2 ^ 96 : Nat) : ℝ) = Q96R from rfl]
        exact div_sub_div_eq_sub_mul_div Q96R_pos.ne'
      rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hdiv Q96R_pos.le
    have hdu0R : (if x0Neg then -((du0 : ℝ) / (u0_96 : ℝ)) else (du0 : ℝ) / (u0_96 : ℝ)) =
        ((uc96 : ℝ) / Q96R - u0Val) / u0Val := by
      dsimp only [du0, x0Neg]; rw [hu0Eq]
      by_cases hlt : uc96 < u0_96
      · simp only [Nat.blt_eq.mpr hlt, ite_true]; rw [nat_sub_eq, Nat.cast_sub hlt.le, div_sub_div_eq_sub_div_mul Q96R_pos.ne']; ring
      · have hb : Nat.blt uc96 u0_96 = false := Bool.eq_false_iff.mpr fun hc => hlt (Nat.blt_eq.mp hc)
        simp only [hb, Bool.false_eq_true, ite_false]; rw [nat_sub_eq, Nat.cast_sub (Nat.le_of_not_lt hlt), div_sub_div_eq_sub_div_mul Q96R_pos.ne']
    have hu0Ge1 : (1 : ℝ) ≤ u0Val := by
      have h2 : (du0 : ℝ) / (u0_96 : ℝ) ≤ 1 / 4 + 1 / Q96R := by
        have hx : (x0_96 : ℝ) / Q96R ≤ 1 / 4 := by
          rw [div_le_div_iff₀ Q96R_pos (by norm_num : (0 : ℝ) < 4), one_mul]
          have h1 : (x0_96 : ℝ) ≤ (2 ^ 94 : ℝ) := by exact_mod_cast hx0Le
          have hq : (4 : ℝ) * (2 ^ 94 : ℝ) = Q96R := four_mul_pow94_eq_Q96R
          linarith
        linarith [(abs_le.mp h1).1]
      have hq : (1 : ℝ) / Q96R ≤ 1 / 4 := div_Q96R_le_of_le (by norm_num) (by norm_num)
      have h3 : (uc96 : ℝ) / Q96R ≤ 3 / 2 * u0Val := by
        by_cases hlt : uc96 < u0_96
        · rw [hu0Eq]; have : (uc96 : ℝ) ≤ (u0_96 : ℝ) := by exact_mod_cast hlt.le
          have : (uc96 : ℝ) / Q96R ≤ (u0_96 : ℝ) / Q96R := div_le_div_of_nonneg_right this Q96R_pos.le
          linarith [hu0Pos]
        · have hsub : ((uc96 - u0_96 : Nat) : ℝ) / (u0_96 : ℝ) ≤ 1 / 2 := by
            have hb : x0Neg = false := Bool.eq_false_iff.mpr fun hc => hlt (Nat.blt_eq.mp hc)
            dsimp only [du0] at h2; rw [hb] at h2; simp only [Bool.false_eq_true, ite_false] at h2; rw [nat_sub_eq] at h2; linarith
          rw [Nat.cast_sub (Nat.le_of_not_lt hlt), div_le_iff₀ ((div_pos_iff_of_pos_right Q96R_pos).mp (hu0Eq ▸ hu0Pos))] at hsub
          rw [hu0Eq]; have : (uc96 : ℝ) ≤ 3 / 2 * (u0_96 : ℝ) := by linarith
          have := div_le_div_of_nonneg_right this Q96R_pos.le; linarith
      have hucLo : (2499 : ℝ) ≤ (uc96 : ℝ) / Q96R := by
        have : (2499 * 2 ^ 96 : ℝ) ≤ (uc96 : ℝ) := by exact_mod_cast huc96Ge
        rw [le_div_iff₀ Q96R_pos]; unfold Q96R; push_cast at this ⊢; linarith
      linarith
    have h2 : |((uc96 : ℝ) / Q96R - u0Val) / u0Val - (ucR - u0Val) / u0Val| ≤ 1 / Q96R := by
      rw [← sub_div, show (uc96 : ℝ) / Q96R - u0Val - (ucR - u0Val) = (uc96 : ℝ) / Q96R - ucR by ring,
        abs_div, abs_of_pos hu0Pos]
      exact (div_le_self (abs_nonneg _) hu0Ge1).trans hucErr
    have h1s : |(if x0Neg then -((x0_96 : ℝ) / Q96R) else (x0_96 : ℝ) / Q96R) - ((uc96 : ℝ) / Q96R - u0Val) / u0Val| ≤ 1 / Q96R := by
      rw [← hdu0R]; cases hx0 : x0Neg
      · simp only [Bool.false_eq_true, ite_false]; exact h1
      · simp only [ite_true]; rw [show -((x0_96 : ℝ) / Q96R) - -((du0 : ℝ) / (u0_96 : ℝ)) = -((x0_96 : ℝ) / Q96R - (du0 : ℝ) / (u0_96 : ℝ)) by ring, abs_neg]; exact h1
    exact (abs_sub_le (if x0Neg then -((x0_96 : ℝ) / Q96R) else (x0_96 : ℝ) / Q96R)
      (((uc96 : ℝ) / Q96R - u0Val) / u0Val) ((ucR - u0Val) / u0Val)).trans (by linarith only [h1s, h2])
  -- `log1pSigned96 x0Neg x0_96` accuracy vs `log(ucR / u0Val)`:
  set res0 := log1pSigned96 x0Neg x0_96
  have hlog0Spec : |signedQ96Val res0 -
      Real.log (1 + if x0Neg then -((x0_96 : ℝ) / Q96R) else (x0_96 : ℝ) / Q96R)| ≤
      (log1pSignedErr96 x0_96 : ℝ) / Q96R :=
    log1pSigned96_spec (xNeg := x0Neg) (x96 := x0_96) (xMax96 := x0_96) le_rfl hx0Le
  have hlog0Err : |signedQ96Val res0 - Real.log (ucR / u0Val)| ≤
      ((log1pSignedErr96 x0_96 : ℝ) + 6) / Q96R := by
    have h1p : 1 + (ucR - u0Val) / u0Val = ucR / u0Val := by rw [one_add_div hu0Pos.ne']; ring
    have hx0R : (x0_96 : ℝ) / Q96R ≤ 1 / 4 := by
      rw [div_le_div_iff₀ Q96R_pos (by norm_num : (0 : ℝ) < 4), one_mul]
      have h1 : (x0_96 : ℝ) ≤ (2 ^ 94 : ℝ) := by exact_mod_cast hx0Le
      have hq : (4 : ℝ) * (2 ^ 94 : ℝ) = Q96R := four_mul_pow94_eq_Q96R
      linarith
    have haGe34 : 3 / 4 ≤ 1 + (if x0Neg then -((x0_96 : ℝ) / Q96R) else (x0_96 : ℝ) / Q96R) := by
      cases hx0 : x0Neg
      · simp only [Bool.false_eq_true, ite_false]; linarith [div_nonneg (Nat.cast_nonneg x0_96) Q96R_pos.le]
      · simp only [ite_true]; linarith
    have haGe : 1 / 2 ≤ 1 + (if x0Neg then -((x0_96 : ℝ) / Q96R) else (x0_96 : ℝ) / Q96R) := by linarith
    have hbGe : 1 / 2 ≤ 1 + (ucR - u0Val) / u0Val := by
      have hq : (3 : ℝ) / Q96R ≤ 1 / 4 := div_Q96R_le_of_le (by norm_num) (by norm_num)
      linarith [(abs_le.mp hx0Diff).2]
    have hlip := abs_log_sub_log_le_two haGe hbGe
    rw [show (1 + (if x0Neg then -((x0_96 : ℝ) / Q96R) else (x0_96 : ℝ) / Q96R)) - (1 + (ucR - u0Val) / u0Val) =
      (if x0Neg then -((x0_96 : ℝ) / Q96R) else (x0_96 : ℝ) / Q96R) - (ucR - u0Val) / u0Val by ring, h1p] at hlip
    have h2 : |Real.log (1 + (if x0Neg then -((x0_96 : ℝ) / Q96R) else (x0_96 : ℝ) / Q96R)) - Real.log (ucR / u0Val)| ≤ 6 / Q96R := by
      linarith
    rw [add_div ((log1pSignedErr96 x0_96 : ℝ)) 6 Q96R]
    exact (abs_sub_le (signedQ96Val res0)
      (Real.log (1 + (if x0Neg then -((x0_96 : ℝ) / Q96R) else (x0_96 : ℝ) / Q96R)))
      (Real.log (ucR / u0Val))).trans (add_le_add hlog0Spec h2)
  -- `logUc96` accuracy vs `Real.log ucR` (and non-underflow since `logUc ≥ 6`!):
  have hlogU0Eq : |Real.log u0Val - (logU0_96 : ℝ) / Q96R| ≤ (cert.anchor.logU0.r : ℝ) / ((2 ^ 80 : Nat) : ℝ) := by
    have hnat : (cert.anchor.logU0.c.toNat : ℝ) = (cert.anchor.logU0.c : ℝ) := by
      have : (cert.anchor.logU0.c.toNat : Int) = cert.anchor.logU0.c := Int.toNat_of_nonneg hlogU0cPos.le
      exact_mod_cast this
    have heq : (logU0_96 : ℝ) / Q96R = (cert.anchor.logU0.c : ℝ) / ((2 ^ 80 : Nat) : ℝ) := by
      dsimp only [logU0_96]
      rw [nat_shiftLeft_mul, Nat.cast_mul, hnat, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
        Q96R_eq_pow96, show (96 : Nat) = 80 + 16 by rfl, pow_add,
        mul_div_mul_right _ _ (by positivity)]
    rw [heq]; exact hlogU0E
  have hlogUcRGe : (7.5 : ℝ) ≤ Real.log ucR :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (exp_7_5_le_2500.trans hucGe)
  have hlogUcEq : (tp.logUc96 : ℝ) / Q96R = (logU0_96 : ℝ) / Q96R + signedQ96Val res0 ∧
      |(tp.logUc96 : ℝ) / Q96R - Real.log ucR| ≤
        (cert.anchor.logU0.r : ℝ) / ((2 ^ 80 : Nat) : ℝ) + ((log1pSignedErr96 x0_96 : ℝ) + 6) / Q96R ∧
      (6 : ℝ) ≤ (tp.logUc96 : ℝ) / Q96R := by
    have hrSmall : (cert.anchor.logU0.r : ℝ) / ((2 ^ 80 : Nat) : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast hrLt
    have hlogSumId : Real.log u0Val + Real.log (ucR / u0Val) = Real.log ucR := by
      rw [Real.log_div (by linarith) hu0Pos.ne']; ring
    have hcombErr : |((logU0_96 : ℝ) / Q96R + signedQ96Val res0) - Real.log ucR| ≤
        (cert.anchor.logU0.r : ℝ) / ((2 ^ 80 : Nat) : ℝ) + ((log1pSignedErr96 x0_96 : ℝ) + 6) / Q96R := by
      rw [← hlogSumId]
      have hsp : (logU0_96 : ℝ) / Q96R + signedQ96Val res0 - (Real.log u0Val + Real.log (ucR / u0Val)) =
          -((Real.log u0Val - (logU0_96 : ℝ) / Q96R)) + (signedQ96Val res0 - Real.log (ucR / u0Val)) := by ring
      rw [hsp]
      calc _ ≤ |-(Real.log u0Val - (logU0_96 : ℝ) / Q96R)| + |signedQ96Val res0 - Real.log (ucR / u0Val)| := abs_add_le _ _
        _ = |Real.log u0Val - (logU0_96 : ℝ) / Q96R| + |signedQ96Val res0 - Real.log (ucR / u0Val)| := by rw [abs_neg]
        _ ≤ _ := add_le_add hlogU0Eq hlog0Err
    have hsumGe6 : (6 : ℝ) ≤ (logU0_96 : ℝ) / Q96R + signedQ96Val res0 := by
      have h1 := log1pSignedErr96_le hx0Le
      have hq : (6 : ℝ) / Q96R ≤ 1 / 1000 := div_Q96R_le_of_le (by norm_num) (by norm_num)
      linarith [(abs_le.mp hcombErr).1]
    have hcastEq : (tp.logUc96 : ℝ) / Q96R = (logU0_96 : ℝ) / Q96R + signedQ96Val res0 := by
      rw [htpLog]
      cases hres1 : res0.1
      · simp only [Bool.false_eq_true, ite_false, signedQ96Val, hres1, nat_add_eq, Nat.cast_add, add_div]
      · simp only [ite_true, signedQ96Val, hres1] at hsumGe6 ⊢
        have hleR : (res0.2 : ℝ) ≤ (logU0_96 : ℝ) := by
          have : (res0.2 : ℝ) / Q96R ≤ (logU0_96 : ℝ) / Q96R := by linarith
          exact (div_le_div_iff_of_pos_right Q96R_pos).mp this
        have hleN : res0.2 ≤ logU0_96 := by exact_mod_cast hleR
        rw [nat_sub_eq, Nat.cast_sub hleN, sub_div]; ring
    rw [hcastEq]
    exact ⟨rfl, hcombErr, hsumGe6⟩
  -- Bound `tp.tailMag96 / Q96R` vs `constTail (tCenter cert)` within `2 / Q48R`!
  set inv2tc96 := Nat.div (Nat.shiftLeft 1 (Nat.add 95 cert.tShift)) tcNum
  set atanC96 := arctan96Once inv2tc96
  set corr1C96 := Nat.div (Nat.div (Nat.shiftLeft t2_96 96) uc96) 12
  set invUcRaw := Nat.div (Nat.shiftLeft 1 192) uc96
  set invUc3_96 := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul invUcRaw invUcRaw) 96) invUcRaw) 96
  set t2Cube := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul t2_96 t2_96) 96) t2_96) 96
  set t2Term := Nat.shiftRight (Nat.mul t2_96 3) 4
  have hinv2tcErr : |(inv2tc96 : ℝ) / Q96R - 1 / (2 * tCenter cert)| ≤ 1 / Q96R := by
    have hdiv := abs_nat_div_sub_le (Nat.shiftLeft 1 (Nat.add 95 cert.tShift)) tcNum htcNumPos
    have hpow : ((Nat.shiftLeft 1 (Nat.add 95 cert.tShift) : Nat) : ℝ) / (tcNum : ℝ) / Q96R =
        1 / (2 * tCenter cert) := by
      rw [← htcEq]; dsimp only [tc96]; rw [nat_shiftLeft_mul, nat_shiftLeft_mul, one_mul, nat_add_eq, nat_sub_eq,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      have h95 : (2 : ℝ) ^ (95 + cert.tShift) * (2 : ℝ) ^ (96 - cert.tShift) * 2 = Q96R * Q96R := by
        rw [← pow_add, ← pow_succ, show (95 + cert.tShift) + (96 - cert.tShift) + 1 = 192 by clear * - hShift; omega,
          Q96R_eq_pow96, ← pow_add]
      have htcNe : (tcNum : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr htcNumPos.ne'
      have h2Ne : (2 : ℝ) ^ (96 - cert.tShift) ≠ 0 := by positivity
      exact pow_2_div_tc_eq htcNe h2Ne Q96R_pos.ne' h95
    have heq : (inv2tc96 : ℝ) / Q96R - 1 / (2 * tCenter cert) =
        ((inv2tc96 : ℝ) - ((Nat.shiftLeft 1 (Nat.add 95 cert.tShift) : Nat) : ℝ) / (tcNum : ℝ)) / Q96R := by
      rw [← hpow]; ring
    rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hdiv Q96R_pos.le
  have hinv2tcLe : inv2tc96 ≤ 2 ^ 89 := by
    have h1 : (inv2tc96 : ℝ) / Q96R ≤ 1 / 200 + 1 / Q96R := by
      have : 1 / (2 * tCenter cert) ≤ 1 / 200 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      linarith [(abs_le.mp hinv2tcErr).2]
    have h2 : (inv2tc96 : ℝ) ≤ ((2 ^ 89 : Nat) : ℝ) := by
      have hq : (1 / 200 + 1 / Q96R) * Q96R ≤ ((2 ^ 89 : Nat) : ℝ) := inv2tc_bound
      have h3 : (inv2tc96 : ℝ) ≤ (1 / 200 + 1 / Q96R) * Q96R := (div_le_iff₀ Q96R_pos).mp h1
      exact h3.trans hq
    exact_mod_cast h2
  have hatanErr : |(atanC96 : ℝ) / Q96R - Real.arctan (1 / (2 * tCenter cert))| ≤ 129 / Q96R := by
    have h1 := arctan96Once_spec hinv2tcLe
    have h2 := (arctan_sub_le ((inv2tc96 : ℝ) / Q96R) (1 / (2 * tCenter cert))).trans hinv2tcErr
    exact (abs_sub_le ((atanC96 : ℝ) / Q96R) (Real.arctan ((inv2tc96 : ℝ) / Q96R))
      (Real.arctan (1 / (2 * tCenter cert)))).trans (by linarith only [h1, h2])
  have hatanLeHalfPi : atanC96 ≤ halfPi96N := by
    have h1 : Real.arctan (1 / (2 * tCenter cert)) ≤ 1 / 200 := by
      have h0 : Real.arctan 0 = 0 := Real.arctan_zero
      have hlip := arctan_sub_le (1 / (2 * tCenter cert)) 0
      rw [h0, sub_zero, sub_zero, abs_of_nonneg (Real.arctan_nonneg.mpr (by positivity)),
        abs_of_nonneg (by positivity)] at hlip
      have hle : 1 / (2 * tCenter cert) ≤ 1 / 200 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      exact hlip.trans hle
    have h2 : (atanC96 : ℝ) / Q96R ≤ 1 := by
      have hq : (129 : ℝ) / Q96R ≤ 1 / 2 := div_Q96R_le_of_le (by norm_num) (by norm_num)
      linarith [(abs_le.mp hatanErr).2]
    have h3 : (atanC96 : ℝ) ≤ (halfPi96N : ℝ) := by
      have hpi : Q96R ≤ (halfPi96N : ℝ) := halfPi96N_ge_Q96R
      linarith [(div_le_iff₀ Q96R_pos).mp h2]
    exact_mod_cast h3
  have hbase1Err : |((Nat.shiftRight (Nat.sub halfPi96N atanC96) 2 : Nat) : ℝ) / Q96R -
      1 / 4 * (Real.pi / 2 - Real.arctan (1 / (2 * tCenter cert)))| ≤ 40 / Q96R := by
    have hsh := abs_nat_shiftRight_sub_le (Nat.sub halfPi96N atanC96) 2
    have h1 : |((Nat.shiftRight (Nat.sub halfPi96N atanC96) 2 : Nat) : ℝ) / Q96R -
        ((halfPi96N : ℝ) / Q96R - (atanC96 : ℝ) / Q96R) / 4| ≤ 1 / Q96R := by
      have hsub : ((Nat.sub halfPi96N atanC96 : Nat) : ℝ) = (halfPi96N : ℝ) - (atanC96 : ℝ) := by
        rw [nat_sub_eq, Nat.cast_sub hatanLeHalfPi]
      have heq : ((Nat.shiftRight (Nat.sub halfPi96N atanC96) 2 : Nat) : ℝ) / Q96R -
          ((halfPi96N : ℝ) / Q96R - (atanC96 : ℝ) / Q96R) / 4 =
          (((Nat.shiftRight (Nat.sub halfPi96N atanC96) 2 : Nat) : ℝ) - ((Nat.sub halfPi96N atanC96 : Nat) : ℝ) / ((2 ^ 2 : Nat) : ℝ)) / Q96R := by
        rw [hsub]; norm_num; ring
      rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hsh Q96R_pos.le
    have h2 : |((halfPi96N : ℝ) / Q96R - (atanC96 : ℝ) / Q96R) / 4 -
        1 / 4 * (Real.pi / 2 - Real.arctan (1 / (2 * tCenter cert)))| ≤ 35 / Q96R := by
      have hsp : ((halfPi96N : ℝ) / Q96R - (atanC96 : ℝ) / Q96R) / 4 -
          1 / 4 * (Real.pi / 2 - Real.arctan (1 / (2 * tCenter cert))) =
          1 / 4 * (((halfPi96N : ℝ) / Q96R - Real.pi / 2) - ((atanC96 : ℝ) / Q96R - Real.arctan (1 / (2 * tCenter cert)))) := by ring
      rw [hsp, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have htri := (abs_sub _ _).trans (add_le_add verifiedQ96Consts.halfPi hatanErr)
      linarith
    exact (abs_sub_le (((Nat.shiftRight (Nat.sub halfPi96N atanC96) 2 : Nat) : ℝ) / Q96R)
      (((halfPi96N : ℝ) / Q96R - (atanC96 : ℝ) / Q96R) / 4)
      (1 / 4 * (Real.pi / 2 - Real.arctan (1 / (2 * tCenter cert))))).trans (by linarith only [h1, h2])
  have hcorr1Err : |(corr1C96 : ℝ) / Q96R - (tCenter cert / 2) / (12 * ucR)| ≤ 4 / Q96R := by
    have hdiv1 := abs_nat_div_sub_le (Nat.div (Nat.shiftLeft t2_96 96) uc96) 12 (by decide)
    have hdiv2 := abs_nat_div_sub_le (Nat.shiftLeft t2_96 96) uc96 hucPosN
    have h1 : |(corr1C96 : ℝ) / Q96R - ((t2_96 : ℝ) / Q96R) / (12 * ((uc96 : ℝ) / Q96R))| ≤ 2 / Q96R := by
      have hA : |(corr1C96 : ℝ) / Q96R - ((Nat.div (Nat.shiftLeft t2_96 96) uc96 : Nat) : ℝ) / (12 * Q96R)| ≤ 1 / Q96R := by
        have heq : (corr1C96 : ℝ) / Q96R - ((Nat.div (Nat.shiftLeft t2_96 96) uc96 : Nat) : ℝ) / (12 * Q96R) =
            ((corr1C96 : ℝ) - ((Nat.div (Nat.shiftLeft t2_96 96) uc96 : Nat) : ℝ) / ((12 : Nat) : ℝ)) / Q96R := by
          norm_num; ring
        rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hdiv1 Q96R_pos.le
      have hB : |((Nat.div (Nat.shiftLeft t2_96 96) uc96 : Nat) : ℝ) / (12 * Q96R) -
          ((t2_96 : ℝ) / Q96R) / (12 * ((uc96 : ℝ) / Q96R))| ≤ 1 / Q96R := by
        have heq : ((Nat.div (Nat.shiftLeft t2_96 96) uc96 : Nat) : ℝ) / (12 * Q96R) -
            ((t2_96 : ℝ) / Q96R) / (12 * ((uc96 : ℝ) / Q96R)) =
            (((Nat.div (Nat.shiftLeft t2_96 96) uc96 : Nat) : ℝ) - ((Nat.shiftLeft t2_96 96 : Nat) : ℝ) / (uc96 : ℝ)) / (12 * Q96R) := by
          rw [nat_shiftLeft_mul, Nat.cast_mul, show ((2 ^ 96 : Nat) : ℝ) = Q96R from rfl]
          exact div_12_sub_div_12 Q96R_pos.ne' (Nat.cast_ne_zero.mpr hucPosN.ne')
        rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 12 * Q96R)]
        calc _ ≤ 1 / (12 * Q96R) := div_le_div_of_nonneg_right hdiv2 (by positivity)
          _ ≤ 1 / Q96R := div_le_div_of_nonneg_left (by norm_num) Q96R_pos (by linarith [Q96R_pos])
      exact (abs_sub_le ((corr1C96 : ℝ) / Q96R)
        (((Nat.div (Nat.shiftLeft t2_96 96) uc96 : Nat) : ℝ) / (12 * Q96R))
        (((t2_96 : ℝ) / Q96R) / (12 * ((uc96 : ℝ) / Q96R)))).trans (by linarith only [hA, hB])
    have h2 : |((t2_96 : ℝ) / Q96R) / (12 * ((uc96 : ℝ) / Q96R)) - (tCenter cert / 2) / (12 * ucR)| ≤ 1 / Q96R := by
      rw [ht2Eq]
      have hucRPos : 0 < ucR := by linarith
      have huc96RPos : (0 : ℝ) < (uc96 : ℝ) / Q96R := div_pos (Nat.cast_pos.mpr hucPosN) Q96R_pos
      have hdenPos : (0 : ℝ) < 12 * ((uc96 : ℝ) / Q96R) * ucR := mul_pos (mul_pos (by norm_num) huc96RPos) hucRPos
      have heq : (tCenter cert / 2) / (12 * ((uc96 : ℝ) / Q96R)) - (tCenter cert / 2) / (12 * ucR) =
          -(tCenter cert / 2) * ((uc96 : ℝ) / Q96R - ucR) / (12 * ((uc96 : ℝ) / Q96R) * ucR) := by
        rw [div_mul_eq_div_div, div_mul_eq_div_div, div_sub_div_same_num huc96RPos.ne' hucRPos.ne',
          div_mul_eq_div_div, div_mul_eq_div_div, div_mul_eq_div_div]; ring
      rw [heq, abs_div, abs_mul, abs_neg, abs_of_nonneg (by linarith), abs_of_pos hdenPos]
      have huc96Ge2 : (2499 : ℝ) ≤ (uc96 : ℝ) / Q96R := by
        have : (2499 * 2 ^ 96 : ℝ) ≤ (uc96 : ℝ) := by exact_mod_cast huc96Ge
        rw [le_div_iff₀ Q96R_pos]; unfold Q96R; push_cast at this ⊢; linarith
      have htcLeUc : tCenter cert / 2 ≤ 12 * ((uc96 : ℝ) / Q96R) * ucR := by
        have h1 : tCenter cert / 2 ≤ ucR := by dsimp only [ucR]; nlinarith only [htcGe100]
        nlinarith only [h1, huc96Ge2, hucGe]
      calc _ ≤ (12 * ((uc96 : ℝ) / Q96R) * ucR) * (1 / Q96R) / (12 * ((uc96 : ℝ) / Q96R) * ucR) :=
            div_le_div_of_nonneg_right (mul_le_mul htcLeUc hucErr (abs_nonneg _) hdenPos.le) hdenPos.le
        _ = 1 / Q96R := mul_div_cancel_left₀ (1 / Q96R) hdenPos.ne'
    exact (abs_sub_le ((corr1C96 : ℝ) / Q96R) (((t2_96 : ℝ) / Q96R) / (12 * ((uc96 : ℝ) / Q96R)))
      ((tCenter cert / 2) / (12 * ucR))).trans (by linarith only [h1, h2])
  -- Show `corr2Neg = true` (since `tc ≥ 100 ⇒ t2 ≥ 50 ⇒ t2^3 ≥ 125000 > (3/16)*t2`) and bound `corr2Mag`!
  have ht2Ge50 : 50 * 2 ^ 96 ≤ t2_96 := by
    have : (50 : ℝ) * Q96R ≤ (t2_96 : ℝ) := by
      have : (50 : ℝ) ≤ (t2_96 : ℝ) / Q96R := by rw [ht2Eq]; linarith
      exact (le_div_iff₀ Q96R_pos).mp this
    unfold Q96R at this; exact_mod_cast this
  have hcorr2True : t2Term < t2Cube := by
    have h1 : t2Term ≤ t2_96 := by
      dsimp only [t2Term]; rw [nat_shiftRight_div, nat_mul_eq]
      exact Nat.div_le_of_le_mul (by rw [mul_comm (2 ^ 4)]; exact Nat.mul_le_mul_left _ (by decide : 3 ≤ 2 ^ 4))
    have hsq : 50 * t2_96 ≤ Nat.shiftRight (Nat.mul t2_96 t2_96) 96 := by
      rw [nat_shiftRight_div, nat_mul_eq]
      have hm : (50 * t2_96) * 2 ^ 96 ≤ t2_96 * t2_96 := by
        calc (50 * t2_96) * 2 ^ 96 = (50 * 2 ^ 96) * t2_96 := by ring
          _ ≤ t2_96 * t2_96 := Nat.mul_le_mul_right _ ht2Ge50
      exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2))).mpr hm
    have hcb : 2500 * t2_96 ≤ t2Cube := by
      dsimp only [t2Cube]; rw [nat_shiftRight_div, nat_mul_eq]
      have hm : (2500 * t2_96) * 2 ^ 96 ≤ Nat.shiftRight (Nat.mul t2_96 t2_96) 96 * t2_96 := by
        calc (2500 * t2_96) * 2 ^ 96 = 50 * (50 * 2 ^ 96) * t2_96 := by ring
          _ ≤ 50 * t2_96 * t2_96 := by
              have := Nat.mul_le_mul_left 50 ht2Ge50
              exact Nat.mul_le_mul_right _ this
          _ ≤ Nat.shiftRight (Nat.mul t2_96 t2_96) 96 * t2_96 := Nat.mul_le_mul_right _ hsq
      exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2))).mpr hm
    have ht2Pos : 0 < t2_96 := lt_of_lt_of_le (by positivity) ht2Ge50
    calc t2Term ≤ t2_96 := h1
      _ = 1 * t2_96 := (Nat.one_mul _).symm
      _ < 2500 * t2_96 := Nat.mul_lt_mul_of_pos_right (by decide : 1 < 2500) ht2Pos
      _ ≤ t2Cube := hcb
  set corr2Mag := Nat.div (Nat.shiftRight (Nat.mul (Nat.sub t2Cube t2Term) invUc3_96) 96) 360
  have hcorr2Err : |(corr2Mag : ℝ) / Q96R - ((tCenter cert / 2) ^ 3 - 3 * (1 / 16) * (tCenter cert / 2)) / (360 * ucR ^ 3)| ≤
      1 / Q48R :=
    buildWindowThetaPlan_corr2_err htcGe100 (htcLeEnd.trans htEndLe) ht2Eq hucPosN hucErr huc96Ge hcorr2True
  have htailErr : |(tp.tailMag96 : ℝ) / Q96R - constTail (tCenter cert)| ≤ 2 / Q48R := by
    have htpTailEq : tp.tailMag96 = Nat.add (Nat.add (Nat.shiftRight (Nat.sub halfPi96N atanC96) 2) corr1C96) corr2Mag := by
      rw [htpTail]
      have hb : Nat.blt t2Term t2Cube = true := Nat.blt_eq.mpr hcorr2True
      simp only [hb, ite_true]; rfl
    rw [htpTailEq]; simp only [nat_add_eq, Nat.cast_add, add_div]
    have hsp : ((Nat.shiftRight (Nat.sub halfPi96N atanC96) 2 : Nat) : ℝ) / Q96R + (corr1C96 : ℝ) / Q96R + (corr2Mag : ℝ) / Q96R -
        constTail (tCenter cert) =
        (((Nat.shiftRight (Nat.sub halfPi96N atanC96) 2 : Nat) : ℝ) / Q96R - 1 / 4 * (Real.pi / 2 - Real.arctan (1 / (2 * tCenter cert)))) +
        ((corr1C96 : ℝ) / Q96R - (tCenter cert / 2) / (12 * ucR)) +
        ((corr2Mag : ℝ) / Q96R - ((tCenter cert / 2) ^ 3 - 3 * (1 / 16) * (tCenter cert / 2)) / (360 * ucR ^ 3)) := by
      unfold constTail; dsimp only [ucR]; ring
    rw [hsp]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    have hq : (40 : ℝ) / Q96R + 4 / Q96R ≤ 1 / Q48R := by
      rw [← add_div]; exact div_Q96R_le_div_Q48R (by norm_num) (by norm_num)
    linarith
  have htailLe2 : (tp.tailMag96 : ℝ) / Q96R ≤ 2 := by
    have hct : constTail (tCenter cert) ≤ 1 := by
      unfold constTail
      have htcPos : 0 < tCenter cert := by linarith
      have ha : 0 ≤ Real.arctan (1 / (2 * tCenter cert)) := Real.arctan_nonneg.mpr (div_nonneg zero_le_one (by linarith))
      have hpi : Real.pi ≤ 3.15 := by linarith [Real.pi_lt_d2]
      have h1 : 1 / 4 * (Real.pi / 2 - Real.arctan (1 / (2 * tCenter cert))) ≤ 0.4 := by linarith
      have h2 : (tCenter cert / 2) / (12 * ucR) ≤ 0.1 := by
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < 12 * ucR)]; dsimp only [ucR]; nlinarith only [htcGe100]
      have h3 : -(3 * (1 / 16) * (tCenter cert / 2) - (tCenter cert / 2) ^ 3) / (360 * ucR ^ 3) ≤ 0.1 := by
        have hnum : -(3 * (1 / 16) * (tCenter cert / 2) - (tCenter cert / 2) ^ 3) ≤ (tCenter cert / 2) ^ 3 := by linarith
        have hden : 360 * ((tCenter cert) ^ 2 / 4) ^ 3 ≤ 360 * ucR ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (sq_nonneg _) (by norm_num)) (by dsimp only [ucR]; linarith) 3) (by norm_num)
        have hdenPos : (0 : ℝ) < 360 * ((tCenter cert) ^ 2 / 4) ^ 3 :=
          mul_pos (by norm_num) (pow_pos (div_pos (sq_pos_of_pos htcPos) (by norm_num)) 3)
        calc _ ≤ (tCenter cert / 2) ^ 3 / (360 * ((tCenter cert) ^ 2 / 4) ^ 3) :=
              div_le_div₀ (pow_nonneg (by linarith) 3) hnum hdenPos hden
          _ = 8 / (360 * (tCenter cert) ^ 3) := cube_div_quarter_sq htcPos.ne'
          _ ≤ 0.1 := by rw [div_le_iff₀ (mul_pos (by norm_num) (pow_pos htcPos 3))]; nlinarith only [htcGe100, sq_nonneg (tCenter cert)]
      have hrew : -((3 * (1 / 16) * (tCenter cert / 2) - (tCenter cert / 2) ^ 3) / (360 * ucR ^ 3)) =
          -(3 * (1 / 16) * (tCenter cert / 2) - (tCenter cert / 2) ^ 3) / (360 * ucR ^ 3) := by ring
      dsimp only [ucR] at h2 h3 hrew; linarith
    have hq : (2 : ℝ) / Q48R ≤ 1 := div_Q48R_le_of_le (by norm_num) (by norm_num)
    linarith [(abs_le.mp htailErr).2]
  -- Now prove `htheta` for EVERY `m < cert.M`!
  refine ⟨ht0Ge100, htEndLe, ?_, ?_, hlogUcEq.2.2, htailLe2,
    buildWindowThetaPlan_sample_spec hShift hrLt hx0Le hucPosN huc96Ge hucErr
      ht0Ge100 htEndLe htcGe100 hlogUcEq.2.1 htailErr htailLe2
      ht0IntGe htEndLtInt hmaxXLe htcEq htcEven htpTc htpInv htpSh htpErrEq⟩
  · rw [htpTc]; exact htcEq
  · rw [htpTc]; exact htcEven

/-! ### 5. Soundness of `checkWindowRSBounds` -/

private theorem checkWindowRSBounds_destruct {cert : OSWindowCert} {invQ48 errRS0_48 : Nat}
    (h : checkWindowRSBounds cert = some (invQ48, errRS0_48)) :
    let t0_96 := Nat.shiftLeft cert.t0Num (Nat.sub 96 cert.tShift)
    let tEnd_96 := Nat.shiftLeft (Nat.add cert.t0Num (Nat.mul (Nat.sub cert.M 1) cert.hNum)) (Nat.sub 96 cert.tShift)
    let Tlo96 := Nat.shiftRight (Nat.mul t0_96 invTwoPi96N) 96
    let Thi96 := Nat.shiftRight (Nat.mul tEnd_96 invTwoPi96N) 96
    let epsLo := Nat.add (Nat.shiftRight t0_96 96) 4
    let epsHi := Nat.add (Nat.shiftRight tEnd_96 96) 4
    let Tlo48 := Nat.shiftRight (Nat.sub Tlo96 epsLo) 48
    let s48 := Nat.sqrt (Nat.shiftLeft Tlo48 48)
    let q48 := Nat.sqrt (Nat.shiftLeft s48 48)
    let invQ := Nat.add (Nat.div (Nat.shiftLeft 1 96) q48) 2
    let invS48 := Nat.add (Nat.div (Nat.shiftLeft 1 96) s48) 2
    let invT48 := Nat.add (Nat.div (Nat.shiftLeft 1 96) Tlo48) 2
    let t34 := Nat.add (Nat.shiftRight (Nat.mul invQ invS48) 48) 2
    let t54 := Nat.add (Nat.shiftRight (Nat.mul invQ invT48) 48) 2
    let invT3 := Nat.add (Nat.shiftRight (Nat.mul (Nat.add (Nat.shiftRight (Nat.mul invT48 invT48) 48) 2) invT48) 48) 2
    let t154 := Nat.add (Nat.shiftRight (Nat.mul t34 invT3) 48) 2
    (Nat.add (Nat.shiftLeft 16 96) epsLo ≤ Tlo96) ∧
    (Nat.add (Nat.shiftLeft (Nat.mul cert.ν cert.ν) 96) epsLo ≤ Tlo96) ∧
    (Nat.add Thi96 epsHi < Nat.shiftLeft (Nat.mul (Nat.add cert.ν 1) (Nat.add cert.ν 1)) 96) ∧
    (0 < q48 ∧ 0 < s48 ∧ 0 < Tlo48) ∧
    invQ = invQ48 ∧
    Nat.add (Nat.add (Nat.add (Nat.div (Nat.add (Nat.mul 25 t54) 3) 4)
                              (Nat.div (Nat.add t154 31) 32))
                     (Nat.div (Nat.add (Nat.mul 13 t34) 9) 10)) 16 = errRS0_48 := by
  intro t0_96 tEnd_96 Tlo96 Thi96 epsLo epsHi Tlo48 s48 q48 invQ invS48 invT48 t34 t54 invT3 t154
  unfold checkWindowRSBounds at h
  obtain ⟨h1, h⟩ := if_none_eq_some h
  obtain ⟨h2, h⟩ := if_none_eq_some h
  have hEq := Option.some.inj h
  rcases Prod.mk.inj hEq with ⟨hInvQ, hErrDef⟩
  obtain ⟨h2a, h2b, h2c⟩ := not_or3_true h2
  have h1t : (Nat.ble (Nat.add (Nat.shiftLeft 16 96) epsLo) Tlo96 &&
      Nat.ble (Nat.add (Nat.shiftLeft (Nat.mul cert.ν cert.ν) 96) epsLo) Tlo96 &&
      Nat.blt (Nat.add Thi96 epsHi) (Nat.shiftLeft (Nat.mul (Nat.add cert.ν 1) (Nat.add cert.ν 1)) 96)) = true := by
    cases hbb : (Nat.ble (Nat.add (Nat.shiftLeft 16 96) epsLo) Tlo96 &&
        Nat.ble (Nat.add (Nat.shiftLeft (Nat.mul cert.ν cert.ν) 96) epsLo) Tlo96 &&
        Nat.blt (Nat.add Thi96 epsHi) (Nat.shiftLeft (Nat.mul (Nat.add cert.ν 1) (Nat.add cert.ν 1)) 96))
    · exfalso; apply h1; rw [hbb]; rfl
    · rfl
  simp only [Bool.and_eq_true] at h1t
  exact ⟨Nat.le_of_ble_eq_true h1t.1.1, Nat.le_of_ble_eq_true h1t.1.2, Nat.blt_eq.mp h1t.2,
    ⟨Nat.pos_of_ne_zero (ne_zero_of_beq_false h2a), Nat.pos_of_ne_zero (ne_zero_of_beq_false h2b),
     Nat.pos_of_ne_zero (ne_zero_of_beq_false h2c)⟩, hInvQ, hErrDef⟩

theorem checkWindowRSBounds_spec {cert : OSWindowCert} {invQ48 errRS0_48 : Nat}
    (hShift : cert.tShift ≤ 80) (_hM1 : 1 ≤ cert.M)
    (h : checkWindowRSBounds cert = some (invQ48, errRS0_48)) :
    4 ≤ cert.ν ∧
    ∀ m < cert.M,
      let tR := gridPoint cert m
      let T := tR / (2 * Real.pi)
      16 ≤ T ∧
      ⌊Real.sqrt T⌋₊ = cert.ν ∧
      T ^ (-(1 / 4) : ℝ) ≤ (invQ48 : ℝ) / Q48R ∧
      hardyZErrorBoundRS₀ tR ≤ (errRS0_48 : ℝ) / Q48R := by
  obtain ⟨hg1, hg2, hg3, hpos3, hInvQ, hErrDef⟩ := checkWindowRSBounds_destruct h
  set t0_96 := Nat.shiftLeft cert.t0Num (Nat.sub 96 cert.tShift)
  set tEnd_96 := Nat.shiftLeft (Nat.add cert.t0Num (Nat.mul (Nat.sub cert.M 1) cert.hNum)) (Nat.sub 96 cert.tShift)
  set Tlo96 := Nat.shiftRight (Nat.mul t0_96 invTwoPi96N) 96
  set Thi96 := Nat.shiftRight (Nat.mul tEnd_96 invTwoPi96N) 96
  set epsLo := Nat.add (Nat.shiftRight t0_96 96) 4
  set epsHi := Nat.add (Nat.shiftRight tEnd_96 96) 4
  have hguards : (Nat.add (Nat.shiftLeft 16 96) epsLo ≤ Tlo96) ∧
      (Nat.add (Nat.shiftLeft (Nat.mul cert.ν cert.ν) 96) epsLo ≤ Tlo96) ∧
      (Nat.add Thi96 epsHi < Nat.shiftLeft (Nat.mul (Nat.add cert.ν 1) (Nat.add cert.ν 1)) 96) :=
    ⟨hg1, hg2, hg3⟩
  have hTloErr : |(Tlo96 : ℝ) / Q96R - gridPoint cert 0 / (2 * Real.pi)| ≤ (epsLo : ℝ) / Q96R := by
    have ht0Eq : (t0_96 : ℝ) / Q96R = gridPoint cert 0 := by
      simpa [t0_96, gridPoint] using gridPoint_exact_shift cert.t0Num cert.tShift hShift
    have hs := abs_nat_shiftRight_sub_le (Nat.mul t0_96 invTwoPi96N) 96
    have hA : |(Tlo96 : ℝ) / Q96R - gridPoint cert 0 * ((invTwoPi96N : ℝ) / Q96R)| ≤ 1 / Q96R := by
      have heq : (Tlo96 : ℝ) / Q96R - gridPoint cert 0 * ((invTwoPi96N : ℝ) / Q96R) =
          ((Tlo96 : ℝ) - ((Nat.mul t0_96 invTwoPi96N : Nat) : ℝ) / Q96R) / Q96R := by
        rw [← ht0Eq, nat_mul_eq, Nat.cast_mul]; ring
      rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hs Q96R_pos.le
    have hB : |gridPoint cert 0 * ((invTwoPi96N : ℝ) / Q96R) - gridPoint cert 0 / (2 * Real.pi)| ≤
        gridPoint cert 0 / Q96R := by
      rw [show gridPoint cert 0 * ((invTwoPi96N : ℝ) / Q96R) - gridPoint cert 0 / (2 * Real.pi) =
        gridPoint cert 0 * ((invTwoPi96N : ℝ) / Q96R - (2 * Real.pi)⁻¹) by rw [mul_sub]; rfl,
        abs_mul, abs_of_nonneg (by rw [← ht0Eq]; exact div_nonneg (Nat.cast_nonneg _) Q96R_pos.le)]
      calc _ ≤ gridPoint cert 0 * (1 / Q96R) := mul_le_mul_of_nonneg_left verifiedQ96Consts.invTwoPi (by rw [← ht0Eq]; exact div_nonneg (Nat.cast_nonneg _) Q96R_pos.le)
        _ = gridPoint cert 0 / Q96R := by ring
    have heps : 1 + gridPoint cert 0 ≤ (epsLo : ℝ) := by
      dsimp only [epsLo]; rw [nat_add_eq, Nat.cast_add, ← ht0Eq]
      have := (nat_shiftRight_bounds t0_96 96).2; unfold Q96R; linarith
    have h3 : 1 / Q96R + gridPoint cert 0 / Q96R ≤ (epsLo : ℝ) / Q96R := by
      rw [← add_div]; exact div_le_div_of_nonneg_right heps Q96R_pos.le
    linarith [abs_sub_le ((Tlo96 : ℝ) / Q96R) (gridPoint cert 0 * ((invTwoPi96N : ℝ) / Q96R)) (gridPoint cert 0 / (2 * Real.pi))]
  have hThiErr : |(Thi96 : ℝ) / Q96R - gridPoint cert (cert.M - 1) / (2 * Real.pi)| ≤ (epsHi : ℝ) / Q96R := by
    have htEEq : (tEnd_96 : ℝ) / Q96R = gridPoint cert (cert.M - 1) := by
      have h1 := gridPoint_exact_shift (Nat.add cert.t0Num (Nat.mul (Nat.sub cert.M 1) cert.hNum)) cert.tShift hShift
      dsimp only [tEnd_96]; unfold gridPoint
      rw [h1, nat_add_eq, nat_mul_eq, nat_sub_eq]
    have hs := abs_nat_shiftRight_sub_le (Nat.mul tEnd_96 invTwoPi96N) 96
    have hA : |(Thi96 : ℝ) / Q96R - gridPoint cert (cert.M - 1) * ((invTwoPi96N : ℝ) / Q96R)| ≤ 1 / Q96R := by
      have heq : (Thi96 : ℝ) / Q96R - gridPoint cert (cert.M - 1) * ((invTwoPi96N : ℝ) / Q96R) =
          ((Thi96 : ℝ) - ((Nat.mul tEnd_96 invTwoPi96N : Nat) : ℝ) / Q96R) / Q96R := by
        rw [← htEEq, nat_mul_eq, Nat.cast_mul]; ring
      rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right hs Q96R_pos.le
    have hB : |gridPoint cert (cert.M - 1) * ((invTwoPi96N : ℝ) / Q96R) - gridPoint cert (cert.M - 1) / (2 * Real.pi)| ≤
        gridPoint cert (cert.M - 1) / Q96R := by
      rw [show gridPoint cert (cert.M - 1) * ((invTwoPi96N : ℝ) / Q96R) - gridPoint cert (cert.M - 1) / (2 * Real.pi) =
        gridPoint cert (cert.M - 1) * ((invTwoPi96N : ℝ) / Q96R - (2 * Real.pi)⁻¹) by rw [mul_sub]; rfl,
        abs_mul, abs_of_nonneg (by rw [← htEEq]; exact div_nonneg (Nat.cast_nonneg _) Q96R_pos.le)]
      calc _ ≤ gridPoint cert (cert.M - 1) * (1 / Q96R) := mul_le_mul_of_nonneg_left verifiedQ96Consts.invTwoPi (by rw [← htEEq]; exact div_nonneg (Nat.cast_nonneg _) Q96R_pos.le)
        _ = gridPoint cert (cert.M - 1) / Q96R := by ring
    have heps : 1 + gridPoint cert (cert.M - 1) ≤ (epsHi : ℝ) := by
      dsimp only [epsHi]; rw [nat_add_eq, Nat.cast_add, ← htEEq]
      have := (nat_shiftRight_bounds tEnd_96 96).2; unfold Q96R; linarith
    have h3 : 1 / Q96R + gridPoint cert (cert.M - 1) / Q96R ≤ (epsHi : ℝ) / Q96R := by
      rw [← add_div]; exact div_le_div_of_nonneg_right heps Q96R_pos.le
    linarith [abs_sub_le ((Thi96 : ℝ) / Q96R) (gridPoint cert (cert.M - 1) * ((invTwoPi96N : ℝ) / Q96R)) (gridPoint cert (cert.M - 1) / (2 * Real.pi))]
  have hTloSub : epsLo ≤ Tlo96 :=
    Nat.le_trans (Nat.le_add_left _ _) (by rw [← nat_add_eq]; exact hguards.1)
  have hTloLb : ((Nat.sub Tlo96 epsLo : Nat) : ℝ) / Q96R ≤ gridPoint cert 0 / (2 * Real.pi) := by
    rw [nat_sub_eq, Nat.cast_sub hTloSub, sub_div]; linarith [(abs_le.mp hTloErr).2]
  have hThiUb : gridPoint cert (cert.M - 1) / (2 * Real.pi) ≤ ((Nat.add Thi96 epsHi : Nat) : ℝ) / Q96R := by
    rw [nat_add_eq, Nat.cast_add, add_div]; linarith [(abs_le.mp hThiErr).1]
  have h16Lb : (16 : ℝ) ≤ ((Nat.sub Tlo96 epsLo : Nat) : ℝ) / Q96R := by
    have hnat : 16 * 2 ^ 96 ≤ Nat.sub Tlo96 epsLo := by
      have hg := hguards.1
      rw [nat_add_eq, nat_shiftLeft_mul] at hg
      rw [nat_sub_eq]; exact Nat.le_sub_of_add_le hg
    have hR : (16 : ℝ) * Q96R ≤ ((Nat.sub Tlo96 epsLo : Nat) : ℝ) := by unfold Q96R; exact_mod_cast hnat
    exact (le_div_iff₀ Q96R_pos).mpr hR
  have hνSqLb : ((cert.ν : ℝ)) ^ 2 ≤ ((Nat.sub Tlo96 epsLo : Nat) : ℝ) / Q96R := by
    have hnat : cert.ν * cert.ν * 2 ^ 96 ≤ Nat.sub Tlo96 epsLo := by
      have hg := hguards.2.1
      rw [nat_add_eq, nat_shiftLeft_mul, nat_mul_eq] at hg
      rw [nat_sub_eq]; exact Nat.le_sub_of_add_le hg
    have hR : (cert.ν : ℝ) ^ 2 * Q96R ≤ ((Nat.sub Tlo96 epsLo : Nat) : ℝ) := by
      rw [sq]; unfold Q96R; exact_mod_cast hnat
    exact (le_div_iff₀ Q96R_pos).mpr hR
  have hνSqUb : ((Nat.add Thi96 epsHi : Nat) : ℝ) / Q96R < (((cert.ν : ℝ) + 1)) ^ 2 := by
    have hnat : Nat.add Thi96 epsHi < (cert.ν + 1) * (cert.ν + 1) * 2 ^ 96 := by
      have hg := hguards.2.2
      rw [nat_shiftLeft_mul, nat_mul_eq, nat_add_eq] at hg
      exact hg
    have hR : ((Nat.add Thi96 epsHi : Nat) : ℝ) < ((cert.ν : ℝ) + 1) ^ 2 * Q96R := by
      rw [sq]; unfold Q96R; exact_mod_cast hnat
    exact (div_lt_iff₀ Q96R_pos).mpr hR
  have hνGe4 : 4 ≤ cert.ν := by
    have hlt : (16 : ℝ) < ((cert.ν : ℝ) + 1) ^ 2 := by
      have hmono : gridPoint cert 0 / (2 * Real.pi) ≤ gridPoint cert (cert.M - 1) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right (gridPoint_mono cert (Nat.zero_le _)) (by positivity)
      linarith
    have h16 : 16 < (cert.ν + 1) * (cert.ν + 1) := by
      have : ((16 : Nat) : ℝ) < (((cert.ν + 1) * (cert.ν + 1) : Nat) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    by_contra hlt3
    have hle4 : cert.ν + 1 ≤ 4 := by clear * - hlt3; omega
    have hle16 : (cert.ν + 1) * (cert.ν + 1) ≤ 16 := (Nat.mul_le_mul hle4 hle4).trans (by decide)
    exact Nat.not_lt_of_ge hle16 h16
  -- Monotonic lower bounds on `Tlo48`, `s48`, `q48` and upper bounds on all negative powers!
  set Tlo48 := Nat.shiftRight (Nat.sub Tlo96 epsLo) 48
  set s48 := Nat.sqrt (Nat.shiftLeft Tlo48 48)
  set q48 := Nat.sqrt (Nat.shiftLeft s48 48)
  have hTlo48Le : (Tlo48 : ℝ) / Q48R ≤ gridPoint cert 0 / (2 * Real.pi) := by
    have h1 := (nat_shiftRight_bounds (Nat.sub Tlo96 epsLo) 48).1
    have hQ : ((2 ^ 48 : Nat) : ℝ) * Q48R = Q96R := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Q48R_eq_pow48, Q96R_eq_Q48R_sq]
    have h2 : (Tlo48 : ℝ) / Q48R ≤ ((Nat.sub Tlo96 epsLo : Nat) : ℝ) / Q96R := by
      rw [← hQ, ← div_div]; exact div_le_div_of_nonneg_right h1 Q48R_pos.le
    exact h2.trans hTloLb
  have hs48Le : (s48 : ℝ) / Q48R ≤ Real.sqrt ((Tlo48 : ℝ) / Q48R) := by
    have hsq : s48 * s48 ≤ Tlo48 * 2 ^ 48 := by
      have h1 : s48 * s48 ≤ Nat.shiftLeft Tlo48 48 := Nat.sqrt_le (Nat.shiftLeft Tlo48 48)
      rw [nat_shiftLeft_mul] at h1; exact h1
    have hR : ((s48 : ℝ) / Q48R) ^ 2 ≤ (Tlo48 : ℝ) / Q48R := by
      have : (s48 : ℝ) * (s48 : ℝ) ≤ (Tlo48 : ℝ) * Q48R := by unfold Q48R Q48; exact_mod_cast hsq
      rw [div_pow, sq, div_le_div_iff₀ (sq_pos_of_pos Q48R_pos) Q48R_pos]; nlinarith only [this, Q48R_pos]
    exact Real.le_sqrt_of_sq_le hR
  have hq48Le : (q48 : ℝ) / Q48R ≤ Real.sqrt ((s48 : ℝ) / Q48R) := by
    have hsq : q48 * q48 ≤ s48 * 2 ^ 48 := by
      have h1 : q48 * q48 ≤ Nat.shiftLeft s48 48 := Nat.sqrt_le (Nat.shiftLeft s48 48)
      rw [nat_shiftLeft_mul] at h1; exact h1
    have hR : ((q48 : ℝ) / Q48R) ^ 2 ≤ (s48 : ℝ) / Q48R := by
      have : (q48 : ℝ) * (q48 : ℝ) ≤ (s48 : ℝ) * Q48R := by unfold Q48R Q48; exact_mod_cast hsq
      rw [div_pow, sq, div_le_div_iff₀ (sq_pos_of_pos Q48R_pos) Q48R_pos]; nlinarith only [this, Q48R_pos]
    exact Real.le_sqrt_of_sq_le hR
  have hinvUp : ∀ (a : Nat), 0 < a →
      1 / ((a : ℝ) / Q48R) ≤ ((Nat.add (Nat.div (Nat.shiftLeft 1 96) a) 2 : Nat) : ℝ) / Q48R := by
    intro a ha
    have h1 : (-1 : ℝ) ≤ ((Nat.div (Nat.shiftLeft 1 96) a : Nat) : ℝ) - ((Nat.shiftLeft 1 96 : Nat) : ℝ) / (a : ℝ) :=
      (abs_le.mp (abs_nat_div_sub_le (Nat.shiftLeft 1 96) a ha)).1
    have hQ : ((Nat.shiftLeft 1 96 : Nat) : ℝ) = Q48R * Q48R := by
      rw [nat_shiftLeft_mul, one_mul, show ((2 ^ 96 : Nat) : ℝ) = Q96R from rfl, Q96R_eq_Q48R_sq]
    rw [hQ] at h1
    have h2 : Q48R / (a : ℝ) ≤ ((Nat.div (Nat.shiftLeft 1 96) a : Nat) : ℝ) / Q48R + 1 / Q48R := by
      have : Q48R * Q48R / (a : ℝ) / Q48R = Q48R / (a : ℝ) := by
        rw [div_right_comm, mul_div_cancel_right₀ _ Q48R_pos.ne']
      rw [← this, ← add_div]; exact div_le_div_of_nonneg_right (by linarith) Q48R_pos.le
    rw [one_div_div, nat_add_eq, Nat.cast_add, add_div]; linarith
  have hmulUp : ∀ (a b : Nat),
      ((a : ℝ) / Q48R) * ((b : ℝ) / Q48R) ≤ ((Nat.add (Nat.shiftRight (Nat.mul a b) 48) 2 : Nat) : ℝ) / Q48R := by
    intro a b
    have h1 : ((a * b : Nat) : ℝ) / ((2 ^ 48 : Nat) : ℝ) < ((Nat.shiftRight (Nat.mul a b) 48 : Nat) : ℝ) + 1 :=
      (nat_shiftRight_bounds (Nat.mul a b) 48).2
    have hQ : ((2 ^ 48 : Nat) : ℝ) = Q48R := by rw [Nat.cast_pow, Nat.cast_ofNat, Q48R_eq_pow48]
    rw [hQ, Nat.cast_mul] at h1
    have h2 : ((a : ℝ) / Q48R) * ((b : ℝ) / Q48R) = (a : ℝ) * (b : ℝ) / Q48R / Q48R := by ring
    rw [h2, nat_add_eq, Nat.cast_add, add_div]
    have h3 := div_le_div_of_nonneg_right h1.le Q48R_pos.le
    rw [add_div] at h3; linarith
  refine ⟨hνGe4, fun m hm => ?_⟩
  intro tR T
  have hTGe0 : gridPoint cert 0 / (2 * Real.pi) ≤ T :=
    div_le_div_of_nonneg_right (gridPoint_mono cert (Nat.zero_le _)) (by positivity)
  have hTLeEnd : T ≤ gridPoint cert (cert.M - 1) / (2 * Real.pi) :=
    div_le_div_of_nonneg_right (gridPoint_mono cert (Nat.le_sub_one_of_lt hm)) (by positivity)
  have hT16 : 16 ≤ T := h16Lb.trans (hTloLb.trans hTGe0)
  have hTpos : 0 < T := by linarith
  have hfloor : ⌊Real.sqrt T⌋₊ = cert.ν := by
    rw [Nat.floor_eq_iff (Real.sqrt_nonneg _)]
    refine ⟨Real.le_sqrt_of_sq_le (hνSqLb.trans (hTloLb.trans hTGe0)), ?_⟩
    exact (Real.sqrt_lt' (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)).mpr (hTLeEnd.trans_lt (hThiUb.trans_lt hνSqUb))
  have hTloLeT : (Tlo48 : ℝ) / Q48R ≤ T := hTlo48Le.trans hTGe0
  have hsLeT : (s48 : ℝ) / Q48R ≤ Real.sqrt T := hs48Le.trans (Real.sqrt_le_sqrt hTloLeT)
  have hqLeT : (q48 : ℝ) / Q48R ≤ Real.sqrt (Real.sqrt T) := hq48Le.trans (Real.sqrt_le_sqrt hsLeT)
  have hneg14 : T ^ (-(1 / 4) : ℝ) = 1 / Real.sqrt (Real.sqrt T) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hTpos.le,
      one_div (T ^ ((1 / 2 : ℝ) * (1 / 2))), ← Real.rpow_neg hTpos.le]
    congr 1; norm_num
  have hneg12 : T ^ (-(1 / 2) : ℝ) = 1 / Real.sqrt T := by
    rw [Real.sqrt_eq_rpow, one_div (T ^ (1 / 2 : ℝ)), ← Real.rpow_neg hTpos.le]
  have hneg1 : T ^ (-(1 : ℝ)) = 1 / T := by rw [Real.rpow_neg_one, one_div]
  have hQ48Bd : T ^ (-(1 / 4) : ℝ) ≤ (invQ48 : ℝ) / Q48R := by
    rw [hneg14, ← hInvQ]
    exact (div_le_div_of_nonneg_left (by norm_num) (div_pos (Nat.cast_pos.mpr hpos3.1) Q48R_pos) hqLeT).trans (hinvUp q48 hpos3.1)
  have hS48Bd : T ^ (-(1 / 2) : ℝ) ≤ ((Nat.add (Nat.div (Nat.shiftLeft 1 96) s48) 2 : Nat) : ℝ) / Q48R := by
    rw [hneg12]
    exact (div_le_div_of_nonneg_left (by norm_num) (div_pos (Nat.cast_pos.mpr hpos3.2.1) Q48R_pos) hsLeT).trans (hinvUp s48 hpos3.2.1)
  have hT48Bd : T ^ (-(1 : ℝ)) ≤ ((Nat.add (Nat.div (Nat.shiftLeft 1 96) Tlo48) 2 : Nat) : ℝ) / Q48R := by
    rw [hneg1]
    exact (div_le_div_of_nonneg_left (by norm_num) (div_pos (Nat.cast_pos.mpr hpos3.2.2) Q48R_pos) hTloLeT).trans (hinvUp Tlo48 hpos3.2.2)
  refine ⟨hT16, hfloor, hQ48Bd, ?_⟩
  set invS48 := Nat.add (Nat.div (Nat.shiftLeft 1 96) s48) 2
  set invT48 := Nat.add (Nat.div (Nat.shiftLeft 1 96) Tlo48) 2
  set t34 := Nat.add (Nat.shiftRight (Nat.mul invQ48 invS48) 48) 2
  set t54 := Nat.add (Nat.shiftRight (Nat.mul invQ48 invT48) 48) 2
  set invT3 := Nat.add (Nat.shiftRight (Nat.mul (Nat.add (Nat.shiftRight (Nat.mul invT48 invT48) 48) 2) invT48) 48) 2
  set t154 := Nat.add (Nat.shiftRight (Nat.mul t34 invT3) 48) 2
  have ht34Bd : T ^ (-(3 / 4) : ℝ) ≤ (t34 : ℝ) / Q48R := by
    have : T ^ (-(3 / 4) : ℝ) = T ^ (-(1 / 4) : ℝ) * T ^ (-(1 / 2) : ℝ) := by rw [← Real.rpow_add hTpos]; congr 1; norm_num
    rw [this]; exact (mul_le_mul hQ48Bd hS48Bd (Real.rpow_nonneg hTpos.le _) (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le)).trans (hmulUp invQ48 invS48)
  have ht54Bd : T ^ (-(5 / 4) : ℝ) ≤ (t54 : ℝ) / Q48R := by
    have : T ^ (-(5 / 4) : ℝ) = T ^ (-(1 / 4) : ℝ) * T ^ (-(1 : ℝ)) := by rw [← Real.rpow_add hTpos]; congr 1; norm_num
    rw [this]; exact (mul_le_mul hQ48Bd hT48Bd (Real.rpow_nonneg hTpos.le _) (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le)).trans (hmulUp invQ48 invT48)
  have ht3Bd : T ^ (-(3 : ℝ)) ≤ (invT3 : ℝ) / Q48R := by
    have h2 : T ^ (-(2 : ℝ)) ≤ ((Nat.add (Nat.shiftRight (Nat.mul invT48 invT48) 48) 2 : Nat) : ℝ) / Q48R := by
      have : T ^ (-(2 : ℝ)) = T ^ (-(1 : ℝ)) * T ^ (-(1 : ℝ)) := by rw [← Real.rpow_add hTpos]; congr 1; norm_num
      rw [this]; exact (mul_le_mul hT48Bd hT48Bd (Real.rpow_nonneg hTpos.le _) (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le)).trans (hmulUp invT48 invT48)
    have : T ^ (-(3 : ℝ)) = T ^ (-(2 : ℝ)) * T ^ (-(1 : ℝ)) := by rw [← Real.rpow_add hTpos]; congr 1; norm_num
    rw [this]; exact (mul_le_mul h2 hT48Bd (Real.rpow_nonneg hTpos.le _) (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le)).trans (hmulUp _ invT48)
  have ht154Bd : T ^ (-(15 / 4) : ℝ) ≤ (t154 : ℝ) / Q48R := by
    have : T ^ (-(15 / 4) : ℝ) = T ^ (-(3 / 4) : ℝ) * T ^ (-(3 : ℝ)) := by rw [← Real.rpow_add hTpos]; congr 1; norm_num
    rw [this]; exact (mul_le_mul ht34Bd ht3Bd (Real.rpow_nonneg hTpos.le _) (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le)).trans (hmulUp t34 invT3)
  have hceil : ∀ (a d : Nat), 0 < d → (a : ℝ) / (d : ℝ) ≤ ((Nat.div (Nat.add a (d - 1)) d : Nat) : ℝ) := by
    intro a d hd
    rw [div_le_iff₀ (Nat.cast_pos.mpr hd)]
    have hnat : a ≤ (a + (d - 1)) / d * d := by
      have hlt := Nat.lt_mul_div_succ (a + (d - 1)) hd
      rw [Nat.mul_succ, mul_comm d] at hlt; clear * - hd hlt; omega
    exact_mod_cast hnat
  unfold hardyZErrorBoundRS₀ hardyZErrorBoundRS
  rw [← hErrDef, hInvQ]
  change (25 / 4 : ℝ) * T ^ (-(5 / 4) : ℝ) + (1 / 32 : ℝ) * T ^ (-(15 / 4) : ℝ) + (13 / 10 : ℝ) * T ^ (-(3 / 4) : ℝ) ≤
    ((Nat.add (Nat.add (Nat.add (Nat.div (Nat.add (Nat.mul 25 t54) 3) 4) (Nat.div (Nat.add t154 31) 32))
      (Nat.div (Nat.add (Nat.mul 13 t34) 9) 10)) 16 : Nat) : ℝ) / Q48R
  simp only [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_ofNat, add_div]
  have hA : (25 / 4 : ℝ) * T ^ (-(5 / 4) : ℝ) ≤ ((Nat.div (25 * t54 + 3) 4 : Nat) : ℝ) / Q48R := by
    have h1 : (25 / 4 : ℝ) * T ^ (-(5 / 4) : ℝ) ≤ ((25 * t54 : Nat) : ℝ) / 4 / Q48R := by
      have := mul_le_mul_of_nonneg_left ht54Bd (by norm_num : (0 : ℝ) ≤ 25 / 4)
      push_cast; linarith
    have hc := hceil (25 * t54) 4 (by decide)
    rw [nat_add_eq] at hc
    exact h1.trans (div_le_div_of_nonneg_right hc Q48R_pos.le)
  have hB : (1 / 32 : ℝ) * T ^ (-(15 / 4) : ℝ) ≤ ((Nat.div (t154 + 31) 32 : Nat) : ℝ) / Q48R := by
    have h1 : (1 / 32 : ℝ) * T ^ (-(15 / 4) : ℝ) ≤ (t154 : ℝ) / 32 / Q48R := by
      have := mul_le_mul_of_nonneg_left ht154Bd (by norm_num : (0 : ℝ) ≤ 1 / 32); linarith
    have hc := hceil t154 32 (by decide)
    rw [nat_add_eq] at hc
    exact h1.trans (div_le_div_of_nonneg_right hc Q48R_pos.le)
  have hC : (13 / 10 : ℝ) * T ^ (-(3 / 4) : ℝ) ≤ ((Nat.div (13 * t34 + 9) 10 : Nat) : ℝ) / Q48R := by
    have h1 : (13 / 10 : ℝ) * T ^ (-(3 / 4) : ℝ) ≤ ((13 * t34 : Nat) : ℝ) / 10 / Q48R := by
      have := mul_le_mul_of_nonneg_left ht34Bd (by norm_num : (0 : ℝ) ≤ 13 / 10)
      push_cast; linarith
    have hc := hceil (13 * t34) 10 (by decide)
    rw [nat_add_eq] at hc
    exact h1.trans (div_le_div_of_nonneg_right hc Q48R_pos.le)
  have h16pos : (0 : ℝ) ≤ (16 : ℝ) / Q48R := by positivity
  linarith only [hA, hB, hC, h16pos]


end Buthe.StageTwo.Opt.OSBridge
