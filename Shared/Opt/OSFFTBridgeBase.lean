import Opt.OSFFTBridgeTrig

/-! # Pure-`Nat` OS-FFT Kernel Bridge — Log, Arctan, and Riemann–Siegel Correction Proofs

Continues `Opt/OSFFTBridgeTrig.lean` with unconditional Mathlib soundness proofs for
`log1pInv96`, `log1pSigned96`, `arctan96Once`, and `correctionN48`.
-/

namespace Buthe.StageTwo.Opt.OSBridge

open Complex Finset Native Enclosure Zeta.RiemannSiegel
open Buthe.StageTwo.Opt
open Buthe.StageTwo.Opt.OSKernel

set_option exponentiation.threshold 2048
set_option maxRecDepth 262144
set_option maxHeartbeats 0

theorem log1p_taylor_bound {x : ℝ} (hx : |x| < 1) (N : Nat) :
    |Real.log (1 + x) - ∑ j ∈ range N, (-1 : ℝ) ^ j * x ^ (j + 1) / (j + 1 : ℝ)| ≤
      |x| ^ (N + 1) / ((N + 1 : ℝ) * (1 - |x|)) := by
  have hneg : |-x| < 1 := by rwa [abs_neg]
  have hsumEq : -∑ i ∈ range N, (-x) ^ (i + 1) / (i + 1 : ℝ) =
      ∑ j ∈ range N, (-1 : ℝ) ^ j * x ^ (j + 1) / (j + 1 : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (-x) ^ (j + 1) = (-1 : ℝ) ^ (j + 1) * x ^ (j + 1) by rw [← mul_pow]; ring, pow_succ]
    ring
  have hhas := Real.hasSum_pow_div_log_of_abs_lt_one hneg
  have htsum : ∑' k : ℕ, (-x) ^ (k + 1) / (k + 1 : ℝ) = -Real.log (1 + x) := by
    simpa [sub_neg_eq_add] using hhas.tsum_eq
  have hsplit := hhas.summable.sum_add_tsum_nat_add N
  rw [htsum] at hsplit
  have hdiff : Real.log (1 + x) - ∑ j ∈ range N, (-1 : ℝ) ^ j * x ^ (j + 1) / (j + 1 : ℝ) =
      -(∑' k : ℕ, (-x) ^ (k + N + 1) / (k + N + 1 : ℝ)) := by
    rw [← hsumEq]; push_cast at hsplit ⊢; linarith
  rw [hdiff, abs_neg]
  have hgeom := (hasSum_geometric_of_lt_one (abs_nonneg x) hx).mul_left
    (|x| ^ (N + 1) / (N + 1 : ℝ))
  have htail_s : Summable (fun k : ℕ => (-x) ^ (k + N + 1) / (k + N + 1 : ℝ)) := by
    have hs := (summable_nat_add_iff N).mpr hhas.summable
    exact hs.congr fun k => by push_cast; ring_nf
  have hmaj : ∀ k : ℕ, ‖(-x) ^ (k + N + 1) / (k + N + 1 : ℝ)‖ ≤
      (|x| ^ (N + 1) / (N + 1 : ℝ)) * |x| ^ k := by
    intro k
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < k + N + 1),
      show k + N + 1 = (N + 1) + k by omega, pow_add, mul_div_right_comm]
    gcongr
    linarith [show (0 : ℝ) ≤ k by positivity]
  have hle_sum : |∑' k : ℕ, (-x) ^ (k + N + 1) / (k + N + 1 : ℝ)| ≤
      |x| ^ (N + 1) / (N + 1 : ℝ) * (1 - |x|)⁻¹ := by
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm htail_s.norm).trans <|
      (htail_s.norm.tsum_le_tsum hmaj hgeom.summable).trans_eq hgeom.tsum_eq
  simpa [div_mul_eq_div_div, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hle_sum

theorem arctan_taylor_bound {y : ℝ} (hy : |y| < 1) (N : Nat) :
    |Real.arctan y - ∑ i ∈ range N, (-1 : ℝ) ^ i * y ^ (2 * i + 1) / (2 * i + 1 : ℝ)| ≤
      |y| ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - |y| ^ 2)) := by
  have hy1 : ‖y‖ < 1 := by rwa [Real.norm_eq_abs]
  have hhas := Real.hasSum_arctan hy1
  have hsplit := hhas.summable.sum_add_tsum_nat_add N
  rw [hhas.tsum_eq] at hsplit
  have hdiff : Real.arctan y - ∑ i ∈ range N, (-1 : ℝ) ^ i * y ^ (2 * i + 1) / (2 * i + 1 : ℝ) =
      ∑' k : ℕ, (-1 : ℝ) ^ (k + N) * y ^ (2 * (k + N) + 1) / (2 * (k + N) + 1 : ℝ) := by
    have hsum : ∑ i ∈ range N, (-1 : ℝ) ^ i * y ^ (2 * i + 1) / ((2 * i + 1 : Nat) : ℝ) =
        ∑ i ∈ range N, (-1 : ℝ) ^ i * y ^ (2 * i + 1) / (2 * (i : ℝ) + 1) :=
      Finset.sum_congr rfl fun i _ => by push_cast; rfl
    have hts : (∑' k : ℕ, (-1 : ℝ) ^ (k + N) * y ^ (2 * (k + N) + 1) / ((2 * (k + N) + 1 : Nat) : ℝ)) =
        ∑' k : ℕ, (-1 : ℝ) ^ (k + N) * y ^ (2 * (k + N) + 1) / (2 * ((k : ℝ) + (N : ℝ)) + 1) := by
      congr 1; ext k; push_cast; ring
    rw [hsum, hts] at hsplit
    linarith
  have hy2 : |y| ^ 2 < 1 := by nlinarith [abs_nonneg y]
  have hgeom := (hasSum_geometric_of_lt_one (sq_nonneg |y|) hy2).mul_left
    (|y| ^ (2 * N + 1) / (2 * N + 1 : ℝ))
  have htail_s : Summable (fun k : ℕ => (-1 : ℝ) ^ (k + N) * y ^ (2 * (k + N) + 1) / (2 * (k + N) + 1 : ℝ)) := by
    have h1 := (summable_nat_add_iff N).mpr hhas.summable
    exact h1.congr fun k => by push_cast; ring
  have hmaj : ∀ k : ℕ, ‖(-1 : ℝ) ^ (k + N) * y ^ (2 * (k + N) + 1) / (2 * (k + N) + 1 : ℝ)‖ ≤
      (|y| ^ (2 * N + 1) / (2 * N + 1 : ℝ)) * (|y| ^ 2) ^ k := by
    intro k
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_pow, abs_of_pos (by positivity : (0 : ℝ) < 2 * (k + N) + 1),
      show 2 * (k + N) + 1 = (2 * N + 1) + 2 * k by omega, pow_add, pow_mul, mul_div_right_comm]
    gcongr
    linarith [show (0 : ℝ) ≤ k by positivity]
  rw [hdiff, ← Real.norm_eq_abs]
  have hle := (norm_tsum_le_tsum_norm htail_s.norm).trans
    ((htail_s.norm.tsum_le_tsum hmaj hgeom.summable).trans_eq hgeom.tsum_eq)
  simpa [div_mul_eq_div_div, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hle

private theorem abs_nat_div_sub_le (a d : Nat) (hd : 0 < d) :
    |((a / d : Nat) : ℝ) - (a : ℝ) / (d : ℝ)| ≤ 1 := by
  have ⟨h1, h2⟩ := nat_div_real_bounds a d hd
  rw [abs_le]; constructor <;> linarith

private theorem log1pInv96Aux_spec {m : Nat} (hm : 32 ≤ m) :
    ∀ (rem k p acc : Nat), 1 ≤ k →
      (k % 2 = 0 → p / m / k ≤ acc) →
      |(p : ℝ) - Q96R / (m : ℝ) ^ (k - 1)| ≤ 2 →
      |((acc : ℝ) / Q96R) - ∑ j ∈ range (k - 1), (-1 : ℝ) ^ j * ((1 : ℝ) / m) ^ (j + 1) / (j + 1 : ℝ)| ≤
        (3 * ((k - 1 : Nat) : ℝ)) / Q96R →
      |((log1pInv96Aux m rem k p acc : ℝ) / Q96R) -
        ∑ j ∈ range (k - 1 + rem), (-1 : ℝ) ^ j * ((1 : ℝ) / m) ^ (j + 1) / (j + 1 : ℝ)| ≤
        (3 * ((k - 1 + rem : Nat) : ℝ)) / Q96R
  | 0, k, _, acc, _, _, _, hacc => by simpa [log1pInv96Aux] using hacc
  | rem + 1, k, p, acc, hk, hev, hp, hacc => by
    unfold log1pInv96Aux
    dsimp only
    have hmPos : 0 < m := by omega
    have hmR : (32 : ℝ) ≤ m := by exact_mod_cast hm
    have hkPos : 0 < k := by omega
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    set p' := Nat.div p m
    set term := Nat.div p' k
    have hp'Err : |(p' : ℝ) - Q96R / (m : ℝ) ^ k| ≤ 2 := by
      have h1 : |(p' : ℝ) - (p : ℝ) / (m : ℝ)| ≤ 1 := abs_nat_div_sub_le p m hmPos
      have h2 : |(p : ℝ) / (m : ℝ) - Q96R / (m : ℝ) ^ k| ≤ 2 / (m : ℝ) := by
        have hpow : (m : ℝ) ^ k = (m : ℝ) ^ (k - 1) * (m : ℝ) := by
          rw [← pow_succ, Nat.sub_add_cancel hk]
        rw [hpow, ← div_div, ← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < (m : ℝ) by linarith)]
        exact div_le_div_of_nonneg_right hp (by linarith)
      have h3 : 2 / (m : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith [abs_sub_le (p' : ℝ) ((p : ℝ) / (m : ℝ)) (Q96R / (m : ℝ) ^ k)]
    have htermErr : |(term : ℝ) - Q96R / (m : ℝ) ^ k / (k : ℝ)| ≤ 3 := by
      have h1 : |(term : ℝ) - (p' : ℝ) / (k : ℝ)| ≤ 1 := abs_nat_div_sub_le p' k hkPos
      have h2 : |(p' : ℝ) / (k : ℝ) - Q96R / (m : ℝ) ^ k / (k : ℝ)| ≤ 2 / (k : ℝ) := by
        rw [← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < (k : ℝ) by linarith)]
        exact div_le_div_of_nonneg_right hp'Err (by linarith)
      have h3 : 2 / (k : ℝ) ≤ 2 := div_le_self (by norm_num) hkR
      linarith [abs_sub_le (term : ℝ) ((p' : ℝ) / (k : ℝ)) (Q96R / (m : ℝ) ^ k / (k : ℝ))]
    have htermDiv : |(term : ℝ) / Q96R - ((1 : ℝ) / m) ^ k / (k : ℝ)| ≤ 3 / Q96R := by
      have heq : (term : ℝ) / Q96R - ((1 : ℝ) / m) ^ k / (k : ℝ) =
          ((term : ℝ) - Q96R / (m : ℝ) ^ k / (k : ℝ)) / Q96R := by
        rw [one_div_pow]; field_simp [Q96R_pos.ne']
      rw [heq, abs_div, abs_of_pos Q96R_pos]
      exact div_le_div_of_nonneg_right htermErr Q96R_pos.le
    have hland : Nat.land k 1 = k % 2 := by simpa using nat_land_mask k 1
    have hsumStep : ∑ j ∈ range k, (-1 : ℝ) ^ j * ((1 : ℝ) / m) ^ (j + 1) / (j + 1 : ℝ) =
        (∑ j ∈ range (k - 1), (-1 : ℝ) ^ j * ((1 : ℝ) / m) ^ (j + 1) / (j + 1 : ℝ)) +
          (-1 : ℝ) ^ (k - 1) * ((1 : ℝ) / m) ^ k / (k : ℝ) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, Finset.sum_range_succ]
      rw [show (k - 1) + 1 = k by omega, show ((k - 1 : Nat) : ℝ) + 1 = (k : ℝ) by exact_mod_cast (show k - 1 + 1 = k by omega)]
    have hacc' : |((if Nat.beq (Nat.land k 1) 1 then Nat.add acc term else Nat.sub acc term : Nat) : ℝ) / Q96R -
        ∑ j ∈ range ((k + 1) - 1), (-1 : ℝ) ^ j * ((1 : ℝ) / m) ^ (j + 1) / (j + 1 : ℝ)| ≤
        (3 * (((k + 1) - 1 : Nat) : ℝ)) / Q96R := by
      rw [show (k + 1) - 1 = k by omega, hsumStep]
      rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
      · have hb : Nat.beq (Nat.land k 1) 1 = false := by rw [hland, hk0]; decide
        simp only [hb, Bool.false_eq_true, ite_false]
        have hle : term ≤ acc := hev hk0
        have hcast : ((Nat.sub acc term : Nat) : ℝ) / Q96R = (acc : ℝ) / Q96R - (term : ℝ) / Q96R := by
          change ((acc - term : Nat) : ℝ) / Q96R = _
          rw [Nat.cast_sub hle, sub_div]
        have hneg1 : (-1 : ℝ) ^ (k - 1) = -1 := by
          obtain ⟨q, rfl⟩ : ∃ q, k = 2 * q := ⟨k / 2, by omega⟩
          have hq : 1 ≤ q := by omega
          rw [show 2 * q - 1 = 2 * (q - 1) + 1 by omega, pow_succ, pow_mul]; norm_num
        rw [hcast, hneg1]
        have hsp : (acc : ℝ) / Q96R - (term : ℝ) / Q96R -
            ((∑ j ∈ range (k - 1), (-1 : ℝ) ^ j * ((1 : ℝ) / m) ^ (j + 1) / (j + 1 : ℝ)) +
              -1 * ((1 : ℝ) / m) ^ k / (k : ℝ)) =
            ((acc : ℝ) / Q96R - ∑ j ∈ range (k - 1), (-1 : ℝ) ^ j * ((1 : ℝ) / m) ^ (j + 1) / (j + 1 : ℝ)) -
            ((term : ℝ) / Q96R - ((1 : ℝ) / m) ^ k / (k : ℝ)) := by ring
        rw [hsp]
        have htri := (abs_sub _ _).trans (add_le_add hacc htermDiv)
        have h3k : (3 * ((k - 1 : Nat) : ℝ)) / Q96R + 3 / Q96R = (3 * (k : ℝ)) / Q96R := by
          rw [Nat.cast_sub hk, Nat.cast_one]; ring
        linarith
      · have hb : Nat.beq (Nat.land k 1) 1 = true := by rw [hland, hk1]; decide
        simp only [hb, ite_true]
        have hcast : ((Nat.add acc term : Nat) : ℝ) / Q96R = (acc : ℝ) / Q96R + (term : ℝ) / Q96R := by
          change ((acc + term : Nat) : ℝ) / Q96R = _; rw [Nat.cast_add, add_div]
        have hpos1 : (-1 : ℝ) ^ (k - 1) = 1 := by
          obtain ⟨q, rfl⟩ : ∃ q, k = 2 * q + 1 := ⟨k / 2, by omega⟩
          rw [Nat.add_sub_cancel, pow_mul]; norm_num
        rw [hcast, hpos1, one_mul]
        have hsp : (acc : ℝ) / Q96R + (term : ℝ) / Q96R -
            ((∑ j ∈ range (k - 1), (-1 : ℝ) ^ j * ((1 : ℝ) / m) ^ (j + 1) / (j + 1 : ℝ)) +
              ((1 : ℝ) / m) ^ k / (k : ℝ)) =
            ((acc : ℝ) / Q96R - ∑ j ∈ range (k - 1), (-1 : ℝ) ^ j * ((1 : ℝ) / m) ^ (j + 1) / (j + 1 : ℝ)) +
            ((term : ℝ) / Q96R - ((1 : ℝ) / m) ^ k / (k : ℝ)) := by ring
        rw [hsp]
        have htri := (abs_add_le _ _).trans (add_le_add hacc htermDiv)
        have h3k : (3 * ((k - 1 : Nat) : ℝ)) / Q96R + 3 / Q96R = (3 * (k : ℝ)) / Q96R := by
          rw [Nat.cast_sub hk, Nat.cast_one]; ring
        linarith
    have hev' : (k + 1) % 2 = 0 → p' / m / (k + 1) ≤ if Nat.beq (Nat.land k 1) 1 then Nat.add acc term else Nat.sub acc term := by
      intro hmod
      have hk1 : k % 2 = 1 := by omega
      have hb : Nat.beq (Nat.land k 1) 1 = true := by rw [hland, hk1]; decide
      simp only [hb, ite_true]
      have h1 : p' / m ≤ p' := Nat.div_le_self p' m
      have h2 : p' / m / (k + 1) ≤ p' / k :=
        (Nat.div_le_div_right h1).trans (Nat.div_le_div_left (by omega) hkPos)
      change p' / m / (k + 1) ≤ acc + p' / k
      omega
    have hrec := log1pInv96Aux_spec hm rem (k + 1) p'
      (if Nat.beq (Nat.land k 1) 1 then Nat.add acc term else Nat.sub acc term)
      (by omega) hev' (by simpa [Nat.add_sub_cancel] using hp'Err) hacc'
    simpa only [nat_add_eq, show (k + 1) - 1 + rem = k - 1 + (rem + 1) by omega] using hrec

theorem log1pInv96_spec {m : Nat} (hm : 32 ≤ m) :
    |((log1pInv96 m : ℝ) / Q96R) - Real.log (1 + 1 / (m : ℝ))| ≤ 64 / Q96R := by
  have hmR : (32 : ℝ) ≤ m := by exact_mod_cast hm
  have hx0 : 0 ≤ (1 : ℝ) / m := by positivity
  have hx1 : |(1 : ℝ) / m| < 1 := by
    rw [abs_of_nonneg hx0, div_lt_one (by linarith)]; linarith
  have hrun : ∀ (steps : Nat), steps ≤ 20 →
      (|(1 : ℝ) / m| ^ (steps + 1) / ((steps + 1 : ℝ) * (1 - |(1 : ℝ) / m|)) ≤ 1 / Q96R) →
      |((log1pInv96Aux m steps 1 (Nat.shiftLeft 1 96) 0 : ℝ) / Q96R) - Real.log (1 + 1 / (m : ℝ))| ≤ 64 / Q96R := by
    intro steps hst htail
    have haux := log1pInv96Aux_spec hm steps 1 (Nat.shiftLeft 1 96) 0 (by omega) (by omega)
      (by simp [Q96R]) (by simp)
    simp only [Nat.sub_self, zero_add] at haux
    have ht := (log1p_taylor_bound hx1 steps).trans htail
    rw [abs_sub_comm] at ht
    have h60 : (3 * (steps : ℝ)) / Q96R + 1 / Q96R ≤ 64 / Q96R := by
      have : (steps : ℝ) ≤ 20 := by exact_mod_cast hst
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) Q96R_pos.le
    linarith [abs_sub_le ((log1pInv96Aux m steps 1 (Nat.shiftLeft 1 96) 0 : ℝ) / Q96R)
      (∑ j ∈ range steps, (-1 : ℝ) ^ j * ((1 : ℝ) / m) ^ (j + 1) / (j + 1 : ℝ)) (Real.log (1 + 1 / (m : ℝ)))]
  unfold log1pInv96
  refine hrun (if Nat.ble 4096 m then 8 else if Nat.ble 512 m then 12 else if Nat.ble 64 m then 16 else 20)
    (by split_ifs <;> decide) ?_
  split_ifs with h4096 h512 h64
  · have hle : (4096 : ℝ) ≤ m := by exact_mod_cast Nat.le_of_ble_eq_true h4096
    have hxLe : |(1 : ℝ) / m| ≤ 1 / 4096 := by rw [abs_of_nonneg hx0]; exact one_div_le_one_div_of_le (by norm_num) hle
    have h1m : (1 : ℝ) - 1 / 4096 ≤ 1 - |(1 : ℝ) / m| := by linarith
    calc |(1 : ℝ) / m| ^ (8 + 1) / ((8 + 1 : ℝ) * (1 - |(1 : ℝ) / m|))
        ≤ (1 / 4096 : ℝ) ^ (8 + 1) / ((8 + 1 : ℝ) * (1 - 1 / 4096)) :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hxLe (8 + 1)) (by norm_num)
            (mul_le_mul_of_nonneg_left h1m (by norm_num))
      _ ≤ 1 / Q96R := by unfold Q96R; norm_num
  · have hle : (512 : ℝ) ≤ m := by exact_mod_cast Nat.le_of_ble_eq_true h512
    have hxLe : |(1 : ℝ) / m| ≤ 1 / 512 := by rw [abs_of_nonneg hx0]; exact one_div_le_one_div_of_le (by norm_num) hle
    have h1m : (1 : ℝ) - 1 / 512 ≤ 1 - |(1 : ℝ) / m| := by linarith
    calc |(1 : ℝ) / m| ^ (12 + 1) / ((12 + 1 : ℝ) * (1 - |(1 : ℝ) / m|))
        ≤ (1 / 512 : ℝ) ^ (12 + 1) / ((12 + 1 : ℝ) * (1 - 1 / 512)) :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hxLe (12 + 1)) (by norm_num)
            (mul_le_mul_of_nonneg_left h1m (by norm_num))
      _ ≤ 1 / Q96R := by unfold Q96R; norm_num
  · have hle : (64 : ℝ) ≤ m := by exact_mod_cast Nat.le_of_ble_eq_true h64
    have hxLe : |(1 : ℝ) / m| ≤ 1 / 64 := by rw [abs_of_nonneg hx0]; exact one_div_le_one_div_of_le (by norm_num) hle
    have h1m : (1 : ℝ) - 1 / 64 ≤ 1 - |(1 : ℝ) / m| := by linarith
    calc |(1 : ℝ) / m| ^ (16 + 1) / ((16 + 1 : ℝ) * (1 - |(1 : ℝ) / m|))
        ≤ (1 / 64 : ℝ) ^ (16 + 1) / ((16 + 1 : ℝ) * (1 - 1 / 64)) :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hxLe (16 + 1)) (by norm_num)
            (mul_le_mul_of_nonneg_left h1m (by norm_num))
      _ ≤ 1 / Q96R := by unfold Q96R; norm_num
  · have hxLe : |(1 : ℝ) / m| ≤ 1 / 32 := by rw [abs_of_nonneg hx0]; exact one_div_le_one_div_of_le (by norm_num) hmR
    have h1m : (1 : ℝ) - 1 / 32 ≤ 1 - |(1 : ℝ) / m| := by linarith
    calc |(1 : ℝ) / m| ^ (20 + 1) / ((20 + 1 : ℝ) * (1 - |(1 : ℝ) / m|))
        ≤ (1 / 32 : ℝ) ^ (20 + 1) / ((20 + 1 : ℝ) * (1 - 1 / 32)) :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hxLe (20 + 1)) (by norm_num)
            (mul_le_mul_of_nonneg_left h1m (by norm_num))
      _ ≤ 1 / Q96R := by unfold Q96R; norm_num

noncomputable def signedQ96Val (p : Bool × Nat) : ℝ :=
  if p.1 then -((p.2 : ℝ) / Q96R) else (p.2 : ℝ) / Q96R

private theorem log1pPosAux_spec {x96 : Nat} (hx : x96 ≤ 2 ^ 94) :
    ∀ (rem k p acc : Nat), 1 ≤ k →
      (k % 2 = 0 → p / k ≤ acc) →
      |(p : ℝ) - Q96R * ((x96 : ℝ) / Q96R) ^ k| ≤ 2 →
      |((acc : ℝ) / Q96R) - ∑ j ∈ range (k - 1), (-1 : ℝ) ^ j * ((x96 : ℝ) / Q96R) ^ (j + 1) / (j + 1 : ℝ)| ≤
        (3 * ((k - 1 : Nat) : ℝ)) / Q96R →
      |((log1pPosAux x96 rem k p acc : ℝ) / Q96R) -
        ∑ j ∈ range (k - 1 + rem), (-1 : ℝ) ^ j * ((x96 : ℝ) / Q96R) ^ (j + 1) / (j + 1 : ℝ)| ≤
        (3 * ((k - 1 + rem : Nat) : ℝ)) / Q96R
  | 0, k, _, acc, _, _, _, hacc => by simpa [log1pPosAux] using hacc
  | rem + 1, k, p, acc, hk, hev, hp, hacc => by
    unfold log1pPosAux; dsimp only
    set xR : ℝ := (x96 : ℝ) / Q96R
    have hxLe : xR ≤ 1 / 4 := by
      calc (x96 : ℝ) / Q96R ≤ ((2 ^ 94 : Nat) : ℝ) / Q96R :=
            div_le_div_of_nonneg_right (by exact_mod_cast hx) Q96R_pos.le
        _ = 1 / 4 := by unfold Q96R; norm_num
    have hx0 : 0 ≤ xR := by positivity
    have hkPos : 0 < k := by omega
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    set term := Nat.div p k
    set p' := Nat.shiftRight (Nat.mul p x96) 96
    have hp'Err : |(p' : ℝ) - Q96R * xR ^ (k + 1)| ≤ 2 := by
      have h1 : |(p' : ℝ) - ((p * x96 : Nat) : ℝ) / Q96R| ≤ 1 := by
        have h0 := abs_nat_shiftRight_sub_le (Nat.mul p x96) 96
        rw [show ((2 ^ 96 : Nat) : ℝ) = Q96R from rfl] at h0
        simpa only [show ((Nat.mul p x96 : Nat) : ℝ) = ((p * x96 : Nat) : ℝ) from rfl] using h0
      have h2 : |((p * x96 : Nat) : ℝ) / Q96R - Q96R * xR ^ (k + 1)| ≤ 2 * xR := by
        have heq : ((p * x96 : Nat) : ℝ) / Q96R - Q96R * xR ^ (k + 1) =
            ((p : ℝ) - Q96R * xR ^ k) * xR := by dsimp only [xR]; push_cast; rw [pow_succ]; ring
        rw [heq, abs_mul, abs_of_nonneg hx0]
        exact mul_le_mul_of_nonneg_right hp hx0
      exact (abs_sub_le (p' : ℝ) (((p * x96 : Nat) : ℝ) / Q96R) (Q96R * xR ^ (k + 1))).trans (by linarith only [h1, h2, hxLe])
    have htermErr : |(term : ℝ) - Q96R * xR ^ k / (k : ℝ)| ≤ 3 := by
      have h1 : |(term : ℝ) - (p : ℝ) / (k : ℝ)| ≤ 1 := abs_nat_div_sub_le p k hkPos
      have h2 : |(p : ℝ) / (k : ℝ) - Q96R * xR ^ k / (k : ℝ)| ≤ 2 / (k : ℝ) := by
        rw [← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < (k : ℝ) by linarith)]
        exact div_le_div_of_nonneg_right hp (by linarith)
      have h3 : 2 / (k : ℝ) ≤ 2 := div_le_self (by norm_num) hkR
      linarith [abs_sub_le (term : ℝ) ((p : ℝ) / (k : ℝ)) (Q96R * xR ^ k / (k : ℝ))]
    have htermDiv : |(term : ℝ) / Q96R - xR ^ k / (k : ℝ)| ≤ 3 / Q96R := by
      have heq : (term : ℝ) / Q96R - xR ^ k / (k : ℝ) = ((term : ℝ) - Q96R * xR ^ k / (k : ℝ)) / Q96R := by
        field_simp [Q96R_pos.ne']
      rw [heq, abs_div, abs_of_pos Q96R_pos]
      exact div_le_div_of_nonneg_right htermErr Q96R_pos.le
    have hland : Nat.land k 1 = k % 2 := by simpa using nat_land_mask k 1
    have hsumStep : ∑ j ∈ range k, (-1 : ℝ) ^ j * xR ^ (j + 1) / (j + 1 : ℝ) =
        (∑ j ∈ range (k - 1), (-1 : ℝ) ^ j * xR ^ (j + 1) / (j + 1 : ℝ)) +
          (-1 : ℝ) ^ (k - 1) * xR ^ k / (k : ℝ) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, Finset.sum_range_succ]
      rw [show (k - 1) + 1 = k by omega, show ((k - 1 : Nat) : ℝ) + 1 = (k : ℝ) by exact_mod_cast (show k - 1 + 1 = k by omega)]
    have hacc' : |((if Nat.beq (Nat.land k 1) 1 then Nat.add acc term else Nat.sub acc term : Nat) : ℝ) / Q96R -
        ∑ j ∈ range ((k + 1) - 1), (-1 : ℝ) ^ j * xR ^ (j + 1) / (j + 1 : ℝ)| ≤
        (3 * (((k + 1) - 1 : Nat) : ℝ)) / Q96R := by
      rw [show (k + 1) - 1 = k by omega, hsumStep]
      rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
      · have hb : Nat.beq (Nat.land k 1) 1 = false := by rw [hland, hk0]; decide
        simp only [hb, Bool.false_eq_true, ite_false]
        have hle : term ≤ acc := hev hk0
        have hcast : ((Nat.sub acc term : Nat) : ℝ) / Q96R = (acc : ℝ) / Q96R - (term : ℝ) / Q96R := by
          change ((acc - term : Nat) : ℝ) / Q96R = _; rw [Nat.cast_sub hle, sub_div]
        have hneg1 : (-1 : ℝ) ^ (k - 1) = -1 := by
          obtain ⟨q, rfl⟩ : ∃ q, k = 2 * q := ⟨k / 2, by omega⟩
          have hq : 1 ≤ q := by omega
          rw [show 2 * q - 1 = 2 * (q - 1) + 1 by omega, pow_succ, pow_mul]; norm_num
        rw [hcast, hneg1]
        have hsp : (acc : ℝ) / Q96R - (term : ℝ) / Q96R -
            ((∑ j ∈ range (k - 1), (-1 : ℝ) ^ j * xR ^ (j + 1) / (j + 1 : ℝ)) + -1 * xR ^ k / (k : ℝ)) =
            ((acc : ℝ) / Q96R - ∑ j ∈ range (k - 1), (-1 : ℝ) ^ j * xR ^ (j + 1) / (j + 1 : ℝ)) -
            ((term : ℝ) / Q96R - xR ^ k / (k : ℝ)) := by ring
        rw [hsp]
        have htri := (abs_sub _ _).trans (add_le_add hacc htermDiv)
        have h3k : (3 * ((k - 1 : Nat) : ℝ)) / Q96R + 3 / Q96R = (3 * (k : ℝ)) / Q96R := by
          rw [Nat.cast_sub hk, Nat.cast_one]; ring
        linarith
      · have hb : Nat.beq (Nat.land k 1) 1 = true := by rw [hland, hk1]; decide
        simp only [hb, ite_true]
        have hcast : ((Nat.add acc term : Nat) : ℝ) / Q96R = (acc : ℝ) / Q96R + (term : ℝ) / Q96R := by
          change ((acc + term : Nat) : ℝ) / Q96R = _; rw [Nat.cast_add, add_div]
        have hpos1 : (-1 : ℝ) ^ (k - 1) = 1 := by
          obtain ⟨q, rfl⟩ : ∃ q, k = 2 * q + 1 := ⟨k / 2, by omega⟩
          rw [Nat.add_sub_cancel, pow_mul]; norm_num
        rw [hcast, hpos1, one_mul]
        have hsp : (acc : ℝ) / Q96R + (term : ℝ) / Q96R -
            ((∑ j ∈ range (k - 1), (-1 : ℝ) ^ j * xR ^ (j + 1) / (j + 1 : ℝ)) + xR ^ k / (k : ℝ)) =
            ((acc : ℝ) / Q96R - ∑ j ∈ range (k - 1), (-1 : ℝ) ^ j * xR ^ (j + 1) / (j + 1 : ℝ)) +
            ((term : ℝ) / Q96R - xR ^ k / (k : ℝ)) := by ring
        rw [hsp]
        have htri := (abs_add_le _ _).trans (add_le_add hacc htermDiv)
        have h3k : (3 * ((k - 1 : Nat) : ℝ)) / Q96R + 3 / Q96R = (3 * (k : ℝ)) / Q96R := by
          rw [Nat.cast_sub hk, Nat.cast_one]; ring
        linarith
    have hev' : (k + 1) % 2 = 0 → p' / (k + 1) ≤ if Nat.beq (Nat.land k 1) 1 then Nat.add acc term else Nat.sub acc term := by
      intro hmod
      have hk1 : k % 2 = 1 := by omega
      have hb : Nat.beq (Nat.land k 1) 1 = true := by rw [hland, hk1]; decide
      simp only [hb, ite_true]
      have hp'Le : p' ≤ p := by
        dsimp only [p']; rw [nat_shiftRight_div, nat_mul_eq]
        have : p * x96 ≤ p * 2 ^ 96 := Nat.mul_le_mul_left p (hx.trans (by decide))
        exact (Nat.div_le_div_right this).trans_eq (Nat.mul_div_cancel p (Nat.pow_pos (by decide : 0 < 2)))
      have h2 : p' / (k + 1) ≤ p / k :=
        (Nat.div_le_div_right hp'Le).trans (Nat.div_le_div_left (by omega) hkPos)
      change p' / (k + 1) ≤ acc + p / k
      omega
    have hrec := log1pPosAux_spec hx rem (k + 1) p'
      (if Nat.beq (Nat.land k 1) 1 then Nat.add acc term else Nat.sub acc term)
      (by omega) hev' hp'Err hacc'
    simpa only [nat_add_eq, show (k + 1) - 1 + rem = k - 1 + (rem + 1) by omega] using hrec

private theorem log1mPosAux_spec {x96 : Nat} (hx : x96 ≤ 2 ^ 94) :
    ∀ (rem k p acc : Nat), 1 ≤ k →
      |(p : ℝ) - Q96R * ((x96 : ℝ) / Q96R) ^ k| ≤ 2 →
      |-((acc : ℝ) / Q96R) - ∑ j ∈ range (k - 1), (-1 : ℝ) ^ j * (-((x96 : ℝ) / Q96R)) ^ (j + 1) / (j + 1 : ℝ)| ≤
        (3 * ((k - 1 : Nat) : ℝ)) / Q96R →
      |-((log1mPosAux x96 rem k p acc : ℝ) / Q96R) -
        ∑ j ∈ range (k - 1 + rem), (-1 : ℝ) ^ j * (-((x96 : ℝ) / Q96R)) ^ (j + 1) / (j + 1 : ℝ)| ≤
        (3 * ((k - 1 + rem : Nat) : ℝ)) / Q96R
  | 0, k, _, acc, _, _, hacc => by simpa [log1mPosAux] using hacc
  | rem + 1, k, p, acc, hk, hp, hacc => by
    unfold log1mPosAux; dsimp only
    set xR : ℝ := (x96 : ℝ) / Q96R
    have hxLe : xR ≤ 1 / 4 := by
      calc (x96 : ℝ) / Q96R ≤ ((2 ^ 94 : Nat) : ℝ) / Q96R :=
            div_le_div_of_nonneg_right (by exact_mod_cast hx) Q96R_pos.le
        _ = 1 / 4 := by unfold Q96R; norm_num
    have hx0 : 0 ≤ xR := by positivity
    have hkPos : 0 < k := by omega
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    set term := Nat.div p k
    set p' := Nat.shiftRight (Nat.mul p x96) 96
    have hp'Err : |(p' : ℝ) - Q96R * xR ^ (k + 1)| ≤ 2 := by
      have h1 : |(p' : ℝ) - ((p * x96 : Nat) : ℝ) / Q96R| ≤ 1 := by
        have h0 := abs_nat_shiftRight_sub_le (Nat.mul p x96) 96
        rw [show ((2 ^ 96 : Nat) : ℝ) = Q96R from rfl] at h0
        simpa only [show ((Nat.mul p x96 : Nat) : ℝ) = ((p * x96 : Nat) : ℝ) from rfl] using h0
      have h2 : |((p * x96 : Nat) : ℝ) / Q96R - Q96R * xR ^ (k + 1)| ≤ 2 * xR := by
        have heq : ((p * x96 : Nat) : ℝ) / Q96R - Q96R * xR ^ (k + 1) =
            ((p : ℝ) - Q96R * xR ^ k) * xR := by dsimp only [xR]; push_cast; rw [pow_succ]; ring
        rw [heq, abs_mul, abs_of_nonneg hx0]
        exact mul_le_mul_of_nonneg_right hp hx0
      exact (abs_sub_le (p' : ℝ) (((p * x96 : Nat) : ℝ) / Q96R) (Q96R * xR ^ (k + 1))).trans (by linarith only [h1, h2, hxLe])
    have htermErr : |(term : ℝ) - Q96R * xR ^ k / (k : ℝ)| ≤ 3 := by
      have h1 : |(term : ℝ) - (p : ℝ) / (k : ℝ)| ≤ 1 := abs_nat_div_sub_le p k hkPos
      have h2 : |(p : ℝ) / (k : ℝ) - Q96R * xR ^ k / (k : ℝ)| ≤ 2 / (k : ℝ) := by
        rw [← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < (k : ℝ) by linarith)]
        exact div_le_div_of_nonneg_right hp (by linarith)
      have h3 : 2 / (k : ℝ) ≤ 2 := div_le_self (by norm_num) hkR
      linarith [abs_sub_le (term : ℝ) ((p : ℝ) / (k : ℝ)) (Q96R * xR ^ k / (k : ℝ))]
    have htermDiv : |(term : ℝ) / Q96R - xR ^ k / (k : ℝ)| ≤ 3 / Q96R := by
      have heq : (term : ℝ) / Q96R - xR ^ k / (k : ℝ) = ((term : ℝ) - Q96R * xR ^ k / (k : ℝ)) / Q96R := by
        field_simp [Q96R_pos.ne']
      rw [heq, abs_div, abs_of_pos Q96R_pos]
      exact div_le_div_of_nonneg_right htermErr Q96R_pos.le
    have hsign : (-1 : ℝ) ^ (k - 1) * (-xR) ^ k = -(xR ^ k) := by
      rw [show (-xR) ^ k = (-1 : ℝ) ^ k * xR ^ k by rw [← mul_pow]; ring,
        ← mul_assoc, ← pow_add, show k - 1 + k = 2 * (k - 1) + 1 by omega, pow_succ, pow_mul]
      norm_num
    have hsumStep : ∑ j ∈ range k, (-1 : ℝ) ^ j * (-xR) ^ (j + 1) / (j + 1 : ℝ) =
        (∑ j ∈ range (k - 1), (-1 : ℝ) ^ j * (-xR) ^ (j + 1) / (j + 1 : ℝ)) - xR ^ k / (k : ℝ) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, Finset.sum_range_succ]
      rw [show (k - 1) + 1 = k by omega,
        show ((k - 1 : Nat) : ℝ) + 1 = (k : ℝ) by exact_mod_cast (show k - 1 + 1 = k by omega), hsign, neg_div]
      ring
    have hacc' : |-(((Nat.add acc term : Nat) : ℝ) / Q96R) -
        ∑ j ∈ range ((k + 1) - 1), (-1 : ℝ) ^ j * (-xR) ^ (j + 1) / (j + 1 : ℝ)| ≤
        (3 * (((k + 1) - 1 : Nat) : ℝ)) / Q96R := by
      rw [show (k + 1) - 1 = k by omega, hsumStep]
      have hcast : -(((Nat.add acc term : Nat) : ℝ) / Q96R) = -((acc : ℝ) / Q96R) - (term : ℝ) / Q96R := by
        change -(((acc + term : Nat) : ℝ) / Q96R) = _; push_cast; ring
      rw [hcast]
      have hsp : -((acc : ℝ) / Q96R) - (term : ℝ) / Q96R -
          ((∑ j ∈ range (k - 1), (-1 : ℝ) ^ j * (-xR) ^ (j + 1) / (j + 1 : ℝ)) - xR ^ k / (k : ℝ)) =
          (-((acc : ℝ) / Q96R) - ∑ j ∈ range (k - 1), (-1 : ℝ) ^ j * (-xR) ^ (j + 1) / (j + 1 : ℝ)) -
          ((term : ℝ) / Q96R - xR ^ k / (k : ℝ)) := by ring
      rw [hsp]
      have htri := (abs_sub _ _).trans (add_le_add hacc htermDiv)
      have h3k : (3 * ((k - 1 : Nat) : ℝ)) / Q96R + 3 / Q96R = (3 * (k : ℝ)) / Q96R := by
        rw [Nat.cast_sub hk, Nat.cast_one]; ring
      linarith
    have hrec := log1mPosAux_spec hx rem (k + 1) p' (Nat.add acc term) (by omega) hp'Err hacc'
    simpa only [nat_add_eq, show (k + 1) - 1 + rem = k - 1 + (rem + 1) by omega] using hrec

private theorem div_Q96R_le_add_max_left (a b c : Nat) :
    ((a + c : Nat) : ℝ) / Q96R ≤ ((Nat.add (max a b) c : Nat) : ℝ) / Q96R := by
  have hle : a + c ≤ Nat.add (max a b) c := by rw [nat_add_eq]; exact Nat.add_le_add_right (le_max_left a b) c
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) Q96R_pos.le

private theorem mul_shiftRight96_lt (a b : Nat) :
    ((a : ℝ) / Q96R) * ((b : ℝ) / Q96R) < ((Nat.shiftRight (Nat.mul a b) 96 : Nat) : ℝ) / Q96R + 1 / Q96R := by
  have h := (nat_shiftRight_bounds (Nat.mul a b) 96).2
  rw [show ((2 ^ 96 : Nat) : ℝ) = Q96R from rfl,
      show ((Nat.mul a b : Nat) : ℝ) = (a : ℝ) * (b : ℝ) by rw [nat_mul_eq, Nat.cast_mul]] at h
  rw [← add_div, lt_div_iff₀ Q96R_pos]
  calc (a : ℝ) / Q96R * ((b : ℝ) / Q96R) * Q96R = (a : ℝ) * (b : ℝ) / Q96R := by field_simp [Q96R_pos.ne']
    _ < _ := h

private theorem mul_shiftRight96_le (a b : Nat) :
    ((Nat.shiftRight (Nat.mul a b) 96 : Nat) : ℝ) / Q96R ≤ ((a : ℝ) / Q96R) * ((b : ℝ) / Q96R) := by
  have h := (nat_shiftRight_bounds (Nat.mul a b) 96).1
  rw [show ((2 ^ 96 : Nat) : ℝ) = Q96R from rfl,
      show ((Nat.mul a b : Nat) : ℝ) = (a : ℝ) * (b : ℝ) by rw [nat_mul_eq, Nat.cast_mul]] at h
  rw [div_le_iff₀ Q96R_pos]
  calc _ ≤ (a : ℝ) * (b : ℝ) / Q96R := h
    _ = (a : ℝ) / Q96R * ((b : ℝ) / Q96R) * Q96R := by field_simp [Q96R_pos.ne']

private theorem log1pSignedErr96_ge_pow3 {x96 xMax96 : Nat} (hx : x96 ≤ xMax96) (h72 : x96 ≤ 2 ^ 72) :
    ((x96 : ℝ) / Q96R) ^ 3 / (3 * (1 - (x96 : ℝ) / Q96R)) + 4 / Q96R ≤
      (log1pSignedErr96 xMax96 : ℝ) / Q96R := by
  set xR : ℝ := (x96 : ℝ) / Q96R
  have hx0 : 0 ≤ xR := by positivity
  have hx72 : xR ≤ 1 / 2 ^ 24 := by
    calc (x96 : ℝ) / Q96R ≤ ((2 ^ 72 : Nat) : ℝ) / Q96R :=
          div_le_div_of_nonneg_right (by exact_mod_cast h72) Q96R_pos.le
      _ = 1 / 2 ^ 24 := by unfold Q96R; norm_num
  have h1m : (1 : ℝ) / 2 ≤ 1 - xR := by linarith only [hx72, show (1 : ℝ) / 2 ^ 24 ≤ 1 / 2 by norm_num]
  have htail : xR ^ 3 / (3 * (1 - xR)) ≤ xR ^ 3 := by
    rw [div_le_iff₀ (by linarith only [h1m])]
    calc xR ^ 3 = xR ^ 3 * 1 := (mul_one _).symm
      _ ≤ xR ^ 3 * (3 * (1 - xR)) := mul_le_mul_of_nonneg_left (by linarith only [h1m]) (pow_nonneg hx0 3)
  unfold log1pSignedErr96; dsimp only
  split_ifs with hm72 hm82 hm87 hm90
  · -- `xMax96 ≤ 2^72`: compare `xR^3 + 4/Q96R` with `(x3 + 16)/Q96R`
    set x2 := Nat.shiftRight (Nat.mul xMax96 xMax96) 96
    set x3 := Nat.shiftRight (Nat.mul x2 xMax96) 96
    set xmR : ℝ := (xMax96 : ℝ) / Q96R
    have hxLe : xR ≤ xmR := div_le_div_of_nonneg_right (by exact_mod_cast hx) Q96R_pos.le
    have hxmLe : xmR ≤ 1 / 2 ^ 24 := by
      have hm72' : xMax96 ≤ 2 ^ 72 := by simpa [nat_shiftLeft_mul] using Nat.le_of_ble_eq_true hm72
      calc (xMax96 : ℝ) / Q96R ≤ ((2 ^ 72 : Nat) : ℝ) / Q96R :=
            div_le_div_of_nonneg_right (by exact_mod_cast hm72') Q96R_pos.le
        _ = 1 / 2 ^ 24 := by unfold Q96R; norm_num
    have hx2Lo : xmR ^ 2 - 1 / Q96R ≤ (x2 : ℝ) / Q96R := by
      have h1 : xmR ^ 2 < (x2 : ℝ) / Q96R + 1 / Q96R := by simpa only [sq] using mul_shiftRight96_lt xMax96 xMax96
      linarith only [h1]
    have hx3Lo : xmR ^ 3 - 2 / Q96R ≤ (x3 : ℝ) / Q96R := by
      have h1 : ((x2 : ℝ) / Q96R) * xmR < (x3 : ℝ) / Q96R + 1 / Q96R := mul_shiftRight96_lt x2 xMax96
      have h2 : (xmR ^ 2 - 1 / Q96R) * xmR ≤ ((x2 : ℝ) / Q96R) * xmR :=
        mul_le_mul_of_nonneg_right hx2Lo (div_nonneg (Nat.cast_nonneg _) Q96R_pos.le)
      have h3 : (1 / Q96R) * xmR ≤ 1 / Q96R := by
        calc _ ≤ (1 / Q96R) * 1 := mul_le_mul_of_nonneg_left (by linarith only [hxmLe, show (1 : ℝ) / 2 ^ 24 ≤ 1 by norm_num]) (by positivity)
          _ = 1 / Q96R := mul_one _
      have hmul : xmR ^ 3 = xmR ^ 2 * xmR := by ring
      linarith only [h1, h2, h3, hmul]
    have hpowLe : xR ^ 3 ≤ xmR ^ 3 := pow_le_pow_left₀ hx0 hxLe 3
    have hcast : ((Nat.add x3 16 : Nat) : ℝ) / Q96R = (x3 : ℝ) / Q96R + 16 / Q96R := by
      change ((x3 + 16 : Nat) : ℝ) / Q96R = _; push_cast; ring
    rw [hcast]; linarith only [htail, hpowLe, hx3Lo, Q96R_pos]
  · have hbound : xR ^ 3 ≤ (1 / 2 ^ 24 : ℝ) ^ 3 := pow_le_pow_left₀ hx0 hx72 3
    have hnum : (1 / 2 ^ 24 : ℝ) ^ 3 + 4 / Q96R ≤ ((Nat.shiftLeft 1 24 + 32 : Nat) : ℝ) / Q96R := by
      rw [nat_shiftLeft_mul]; unfold Q96R; norm_num
    calc xR ^ 3 / (3 * (1 - xR)) + 4 / Q96R ≤ (1 / 2 ^ 24 : ℝ) ^ 3 + 4 / Q96R := add_le_add (htail.trans hbound) le_rfl
      _ ≤ ((Nat.shiftLeft 1 24 + 32 : Nat) : ℝ) / Q96R := hnum
      _ ≤ _ := div_Q96R_le_add_max_left _ _ _
  · have hbound : xR ^ 3 ≤ (1 / 2 ^ 24 : ℝ) ^ 3 := pow_le_pow_left₀ hx0 hx72 3
    have hnum : (1 / 2 ^ 24 : ℝ) ^ 3 + 4 / Q96R ≤ ((Nat.shiftLeft 1 40 + 64 : Nat) : ℝ) / Q96R := by
      rw [nat_shiftLeft_mul]; unfold Q96R; norm_num
    calc xR ^ 3 / (3 * (1 - xR)) + 4 / Q96R ≤ (1 / 2 ^ 24 : ℝ) ^ 3 + 4 / Q96R := add_le_add (htail.trans hbound) le_rfl
      _ ≤ ((Nat.shiftLeft 1 40 + 64 : Nat) : ℝ) / Q96R := hnum
      _ ≤ _ := div_Q96R_le_add_max_left _ _ _
  · have hbound : xR ^ 3 ≤ (1 / 2 ^ 24 : ℝ) ^ 3 := pow_le_pow_left₀ hx0 hx72 3
    have hnum : (1 / 2 ^ 24 : ℝ) ^ 3 + 4 / Q96R ≤ ((Nat.add (Nat.shiftLeft 1 41) 128 : Nat) : ℝ) / Q96R := by
      rw [nat_add_eq, nat_shiftLeft_mul]; unfold Q96R; norm_num
    exact (add_le_add (htail.trans hbound) le_rfl).trans hnum
  · have hbound : xR ^ 3 ≤ (1 / 2 ^ 24 : ℝ) ^ 3 := pow_le_pow_left₀ hx0 hx72 3
    have hnum : (1 / 2 ^ 24 : ℝ) ^ 3 + 4 / Q96R ≤ ((Nat.add (Nat.shiftLeft 1 43) 256 : Nat) : ℝ) / Q96R := by
      rw [nat_add_eq, nat_shiftLeft_mul]; unfold Q96R; norm_num
    exact (add_le_add (htail.trans hbound) le_rfl).trans hnum

private theorem log1pSignedErr96_ge_pow4 {x96 xMax96 : Nat} (hx : x96 ≤ xMax96) (h82 : x96 ≤ 2 ^ 82)
    (hgt72 : 2 ^ 72 < xMax96) :
    ((x96 : ℝ) / Q96R) ^ 4 / (4 * (1 - (x96 : ℝ) / Q96R)) + 12 / Q96R ≤
      (log1pSignedErr96 xMax96 : ℝ) / Q96R := by
  set xR : ℝ := (x96 : ℝ) / Q96R
  have hx0 : 0 ≤ xR := by positivity
  have hx82 : xR ≤ 1 / 2 ^ 14 := by
    calc (x96 : ℝ) / Q96R ≤ ((2 ^ 82 : Nat) : ℝ) / Q96R :=
          div_le_div_of_nonneg_right (by exact_mod_cast h82) Q96R_pos.le
      _ = 1 / 2 ^ 14 := by unfold Q96R; norm_num
  have h1m : (1 : ℝ) / 2 ≤ 1 - xR := by linarith only [hx82, show (1 : ℝ) / 2 ^ 14 ≤ 1 / 2 by norm_num]
  have htail : xR ^ 4 / (4 * (1 - xR)) ≤ xR ^ 4 := by
    rw [div_le_iff₀ (by linarith only [h1m])]
    calc xR ^ 4 = xR ^ 4 * 1 := (mul_one _).symm
      _ ≤ xR ^ 4 * (4 * (1 - xR)) := mul_le_mul_of_nonneg_left (by linarith only [h1m]) (pow_nonneg hx0 4)
  unfold log1pSignedErr96; dsimp only
  have hnot72 : Nat.ble xMax96 (Nat.shiftLeft 1 72) = false :=
    Bool.eq_false_iff.mpr fun h => by have := Nat.le_of_ble_eq_true h; simp [nat_shiftLeft_mul] at this; omega
  simp only [hnot72, Bool.false_eq_true, ite_false]
  split_ifs with hm82 hm87 hm90
  · set x2 := Nat.shiftRight (Nat.mul xMax96 xMax96) 96
    set x4 := Nat.shiftRight (Nat.mul x2 x2) 96
    set xmR : ℝ := (xMax96 : ℝ) / Q96R
    have hxLe : xR ≤ xmR := div_le_div_of_nonneg_right (by exact_mod_cast hx) Q96R_pos.le
    have hxmLe : xmR ≤ 1 / 2 ^ 14 := by
      have hm82' : xMax96 ≤ 2 ^ 82 := by simpa [nat_shiftLeft_mul] using Nat.le_of_ble_eq_true hm82
      calc (xMax96 : ℝ) / Q96R ≤ ((2 ^ 82 : Nat) : ℝ) / Q96R :=
            div_le_div_of_nonneg_right (by exact_mod_cast hm82') Q96R_pos.le
        _ = 1 / 2 ^ 14 := by unfold Q96R; norm_num
    have hxm0 : 0 ≤ xmR := div_nonneg (Nat.cast_nonneg _) Q96R_pos.le
    have hx2Lo : xmR ^ 2 - 1 / Q96R ≤ (x2 : ℝ) / Q96R := by
      have h1 : xmR ^ 2 < (x2 : ℝ) / Q96R + 1 / Q96R := by simpa only [sq] using mul_shiftRight96_lt xMax96 xMax96
      linarith only [h1]
    have hx4Lo : xmR ^ 4 - 3 / Q96R ≤ (x4 : ℝ) / Q96R := by
      have h1 : ((x2 : ℝ) / Q96R) ^ 2 < (x4 : ℝ) / Q96R + 1 / Q96R := by simpa only [sq] using mul_shiftRight96_lt x2 x2
      have hxm2 : xmR ^ 2 ≤ 1 := pow_le_one₀ hxm0 (by linarith only [hxmLe, show (1 : ℝ) / 2 ^ 14 ≤ 1 by norm_num])
      have h2 : xmR ^ 4 - 2 / Q96R ≤ ((x2 : ℝ) / Q96R) ^ 2 := by
        have hsq : xmR ^ 4 - 2 * xmR ^ 2 / Q96R ≤ ((x2 : ℝ) / Q96R) ^ 2 := by
          by_cases hpos : 0 ≤ xmR ^ 2 - 1 / Q96R
          · have hsq1 : (xmR ^ 2 - 1 / Q96R) ^ 2 ≤ ((x2 : ℝ) / Q96R) ^ 2 := pow_le_pow_left₀ hpos hx2Lo 2
            nlinarith only [hsq1, sq_nonneg (1 / Q96R)]
          · nlinarith only [hpos, sq_nonneg ((x2 : ℝ) / Q96R), sq_nonneg (xmR ^ 2)]
        have : 2 * xmR ^ 2 / Q96R ≤ 2 / Q96R := div_le_div_of_nonneg_right (by linarith only [hxm2]) Q96R_pos.le
        linarith only [hsq, this]
      linarith only [h1, h2]
    have hpowLe : xR ^ 4 ≤ xmR ^ 4 := pow_le_pow_left₀ hx0 hxLe 4
    have hmax : (x4 : ℝ) / Q96R + 32 / Q96R ≤ ((Nat.add (max (Nat.shiftLeft 1 24) x4) 32 : Nat) : ℝ) / Q96R := by
      have hle : x4 + 32 ≤ Nat.add (max (Nat.shiftLeft 1 24) x4) 32 := by rw [nat_add_eq]; exact Nat.add_le_add_right (le_max_right _ _) 32
      have hR : ((x4 + 32 : Nat) : ℝ) / Q96R ≤ ((Nat.add (max (Nat.shiftLeft 1 24) x4) 32 : Nat) : ℝ) / Q96R :=
        div_le_div_of_nonneg_right (by exact_mod_cast hle) Q96R_pos.le
      simpa only [Nat.cast_add, Nat.cast_ofNat, add_div] using hR
    linarith only [htail, hpowLe, hx4Lo, hmax, Q96R_pos]
  · have hbound : xR ^ 4 ≤ (1 / 2 ^ 14 : ℝ) ^ 4 := pow_le_pow_left₀ hx0 hx82 4
    have hnum : (1 / 2 ^ 14 : ℝ) ^ 4 + 12 / Q96R ≤ ((Nat.shiftLeft 1 40 + 64 : Nat) : ℝ) / Q96R := by
      rw [nat_shiftLeft_mul]; unfold Q96R; norm_num
    calc xR ^ 4 / (4 * (1 - xR)) + 12 / Q96R ≤ (1 / 2 ^ 14 : ℝ) ^ 4 + 12 / Q96R := add_le_add (htail.trans hbound) le_rfl
      _ ≤ ((Nat.shiftLeft 1 40 + 64 : Nat) : ℝ) / Q96R := hnum
      _ ≤ _ := div_Q96R_le_add_max_left _ _ _
  · have hbound : xR ^ 4 ≤ (1 / 2 ^ 14 : ℝ) ^ 4 := pow_le_pow_left₀ hx0 hx82 4
    have hnum : (1 / 2 ^ 14 : ℝ) ^ 4 + 12 / Q96R ≤ ((Nat.add (Nat.shiftLeft 1 41) 128 : Nat) : ℝ) / Q96R := by
      rw [nat_add_eq, nat_shiftLeft_mul]; unfold Q96R; norm_num
    exact (add_le_add (htail.trans hbound) le_rfl).trans hnum
  · have hbound : xR ^ 4 ≤ (1 / 2 ^ 14 : ℝ) ^ 4 := pow_le_pow_left₀ hx0 hx82 4
    have hnum : (1 / 2 ^ 14 : ℝ) ^ 4 + 12 / Q96R ≤ ((Nat.add (Nat.shiftLeft 1 43) 256 : Nat) : ℝ) / Q96R := by
      rw [nat_add_eq, nat_shiftLeft_mul]; unfold Q96R; norm_num
    exact (add_le_add (htail.trans hbound) le_rfl).trans hnum

private theorem log1pSignedErr96_ge_pow6 {x96 xMax96 : Nat} (hx : x96 ≤ xMax96) (h87 : x96 ≤ 2 ^ 87)
    (hgt82 : 2 ^ 82 < xMax96) :
    ((x96 : ℝ) / Q96R) ^ 6 / (6 * (1 - (x96 : ℝ) / Q96R)) + 24 / Q96R ≤
      (log1pSignedErr96 xMax96 : ℝ) / Q96R := by
  set xR : ℝ := (x96 : ℝ) / Q96R
  have hx0 : 0 ≤ xR := by positivity
  have hx87 : xR ≤ 1 / 2 ^ 9 := by
    calc (x96 : ℝ) / Q96R ≤ ((2 ^ 87 : Nat) : ℝ) / Q96R :=
          div_le_div_of_nonneg_right (by exact_mod_cast h87) Q96R_pos.le
      _ = 1 / 2 ^ 9 := by unfold Q96R; norm_num
  have h1m : (5 : ℝ) / 6 ≤ 1 - xR := by linarith only [hx87, show (1 : ℝ) / 2 ^ 9 ≤ 1 / 6 by norm_num]
  have htail : xR ^ 6 / (6 * (1 - xR)) ≤ xR ^ 6 / 5 := by
    rw [div_le_div_iff₀ (by linarith only [h1m]) (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by linarith only [h1m]) (pow_nonneg hx0 6)
  unfold log1pSignedErr96; dsimp only
  have hnot72 : Nat.ble xMax96 (Nat.shiftLeft 1 72) = false :=
    Bool.eq_false_iff.mpr fun h => by have := Nat.le_of_ble_eq_true h; simp [nat_shiftLeft_mul] at this; omega
  have hnot82 : Nat.ble xMax96 (Nat.shiftLeft 1 82) = false :=
    Bool.eq_false_iff.mpr fun h => by have := Nat.le_of_ble_eq_true h; simp [nat_shiftLeft_mul] at this; omega
  simp only [hnot72, hnot82, Bool.false_eq_true, ite_false]
  split_ifs with hm87 hm90
  · set x2 := Nat.shiftRight (Nat.mul xMax96 xMax96) 96
    set x4 := Nat.shiftRight (Nat.mul x2 x2) 96
    set x6 := Nat.shiftRight (Nat.mul x4 x2) 96
    set xmR : ℝ := (xMax96 : ℝ) / Q96R
    have hxLe : xR ≤ xmR := div_le_div_of_nonneg_right (by exact_mod_cast hx) Q96R_pos.le
    have hxmLe : xmR ≤ 1 / 2 ^ 9 := by
      have hm87' : xMax96 ≤ 2 ^ 87 := by simpa [nat_shiftLeft_mul] using Nat.le_of_ble_eq_true hm87
      calc (xMax96 : ℝ) / Q96R ≤ ((2 ^ 87 : Nat) : ℝ) / Q96R :=
            div_le_div_of_nonneg_right (by exact_mod_cast hm87') Q96R_pos.le
        _ = 1 / 2 ^ 9 := by unfold Q96R; norm_num
    have hxm0 : 0 ≤ xmR := div_nonneg (Nat.cast_nonneg _) Q96R_pos.le
    have hx2Lo : xmR ^ 2 - 1 / Q96R ≤ (x2 : ℝ) / Q96R := by
      have h1 : xmR ^ 2 < (x2 : ℝ) / Q96R + 1 / Q96R := by simpa only [sq] using mul_shiftRight96_lt xMax96 xMax96
      linarith only [h1]
    have hx2Le : (x2 : ℝ) / Q96R ≤ 1 := by
      have h1 : (x2 : ℝ) / Q96R ≤ xmR ^ 2 := by simpa only [sq] using mul_shiftRight96_le xMax96 xMax96
      exact h1.trans (pow_le_one₀ hxm0 (by linarith only [hxmLe, show (1 : ℝ) / 2 ^ 9 ≤ 1 by norm_num]))
    have hx4Lo : xmR ^ 4 - 3 / Q96R ≤ (x4 : ℝ) / Q96R := by
      have h1 : ((x2 : ℝ) / Q96R) ^ 2 < (x4 : ℝ) / Q96R + 1 / Q96R := by simpa only [sq] using mul_shiftRight96_lt x2 x2
      have hxm2 : xmR ^ 2 ≤ 1 := pow_le_one₀ hxm0 (by linarith only [hxmLe, show (1 : ℝ) / 2 ^ 9 ≤ 1 by norm_num])
      have h2 : xmR ^ 4 - 2 / Q96R ≤ ((x2 : ℝ) / Q96R) ^ 2 := by
        by_cases hpos : 0 ≤ xmR ^ 2 - 1 / Q96R
        · have hsq1 : (xmR ^ 2 - 1 / Q96R) ^ 2 ≤ ((x2 : ℝ) / Q96R) ^ 2 := pow_le_pow_left₀ hpos hx2Lo 2
          have : 2 * xmR ^ 2 / Q96R ≤ 2 / Q96R := div_le_div_of_nonneg_right (by linarith only [hxm2]) Q96R_pos.le
          nlinarith only [hsq1, sq_nonneg (1 / Q96R), this]
        · have : 2 * xmR ^ 2 / Q96R ≤ 2 / Q96R := div_le_div_of_nonneg_right (by linarith only [hxm2]) Q96R_pos.le
          nlinarith only [hpos, sq_nonneg ((x2 : ℝ) / Q96R), sq_nonneg (xmR ^ 2), this]
      linarith only [h1, h2]
    have hx6Lo : xmR ^ 6 - 5 / Q96R ≤ (x6 : ℝ) / Q96R := by
      have h1 : ((x4 : ℝ) / Q96R) * ((x2 : ℝ) / Q96R) < (x6 : ℝ) / Q96R + 1 / Q96R := mul_shiftRight96_lt x4 x2
      have hxm4 : xmR ^ 4 ≤ 1 := pow_le_one₀ hxm0 (by linarith only [hxmLe, show (1 : ℝ) / 2 ^ 9 ≤ 1 by norm_num])
      have h2 : xmR ^ 6 - 4 / Q96R ≤ ((x4 : ℝ) / Q96R) * ((x2 : ℝ) / Q96R) := by
        have hstep1 : (xmR ^ 4 - 3 / Q96R) * ((x2 : ℝ) / Q96R) ≤ ((x4 : ℝ) / Q96R) * ((x2 : ℝ) / Q96R) :=
          mul_le_mul_of_nonneg_right hx4Lo (by positivity)
        have hstep2 : xmR ^ 4 * (xmR ^ 2 - 1 / Q96R) ≤ xmR ^ 4 * ((x2 : ℝ) / Q96R) :=
          mul_le_mul_of_nonneg_left hx2Lo (by positivity)
        have h3 : (3 / Q96R) * ((x2 : ℝ) / Q96R) ≤ 3 / Q96R := by
          calc _ ≤ (3 / Q96R) * 1 := mul_le_mul_of_nonneg_left hx2Le (by positivity)
            _ = 3 / Q96R := mul_one _
        have h4 : xmR ^ 4 * (1 / Q96R) ≤ 1 / Q96R := by
          calc _ ≤ 1 * (1 / Q96R) := mul_le_mul_of_nonneg_right hxm4 (by positivity)
            _ = 1 / Q96R := one_mul _
        have : xmR ^ 6 = xmR ^ 4 * xmR ^ 2 := by ring
        linarith only [hstep1, hstep2, h3, h4, this]
      linarith only [h1, h2]
    have hpowLe : xR ^ 6 ≤ xmR ^ 6 := pow_le_pow_left₀ hx0 hxLe 6
    have h5 : xR ^ 6 / 5 ≤ xmR ^ 6 := by linarith only [hpowLe, pow_nonneg hx0 6]
    have hmax : (x6 : ℝ) / Q96R + 64 / Q96R ≤ ((Nat.add (max (Nat.shiftLeft 1 40) x6) 64 : Nat) : ℝ) / Q96R := by
      have hle : x6 + 64 ≤ Nat.add (max (Nat.shiftLeft 1 40) x6) 64 := by rw [nat_add_eq]; exact Nat.add_le_add_right (le_max_right _ _) 64
      have hR : ((x6 + 64 : Nat) : ℝ) / Q96R ≤ ((Nat.add (max (Nat.shiftLeft 1 40) x6) 64 : Nat) : ℝ) / Q96R :=
        div_le_div_of_nonneg_right (by exact_mod_cast hle) Q96R_pos.le
      simpa only [Nat.cast_add, Nat.cast_ofNat, add_div] using hR
    linarith only [htail, h5, hx6Lo, hmax, Q96R_pos]
  · have hbound : xR ^ 6 / 5 ≤ (1 / 2 ^ 9 : ℝ) ^ 6 / 5 := div_le_div_of_nonneg_right (pow_le_pow_left₀ hx0 hx87 6) (by norm_num)
    have hnum : (1 / 2 ^ 9 : ℝ) ^ 6 / 5 + 24 / Q96R ≤ ((Nat.add (Nat.shiftLeft 1 41) 128 : Nat) : ℝ) / Q96R := by
      rw [nat_add_eq, nat_shiftLeft_mul]; unfold Q96R; norm_num
    exact (add_le_add (htail.trans hbound) le_rfl).trans hnum
  · have hbound : xR ^ 6 / 5 ≤ (1 / 2 ^ 9 : ℝ) ^ 6 / 5 := div_le_div_of_nonneg_right (pow_le_pow_left₀ hx0 hx87 6) (by norm_num)
    have hnum : (1 / 2 ^ 9 : ℝ) ^ 6 / 5 + 24 / Q96R ≤ ((Nat.add (Nat.shiftLeft 1 43) 256 : Nat) : ℝ) / Q96R := by
      rw [nat_add_eq, nat_shiftLeft_mul]; unfold Q96R; norm_num
    exact (add_le_add (htail.trans hbound) le_rfl).trans hnum

theorem log1pSigned96_spec {xNeg : Bool} {x96 xMax96 : Nat}
    (hx : x96 ≤ xMax96) (hMax : xMax96 ≤ 2 ^ 94) :
    |signedQ96Val (log1pSigned96 xNeg x96) -
      Real.log (1 + (if xNeg then -((x96 : ℝ) / Q96R) else (x96 : ℝ) / Q96R))| ≤
      (log1pSignedErr96 xMax96 : ℝ) / Q96R := by
  set xR : ℝ := (x96 : ℝ) / Q96R
  set sR : ℝ := if xNeg then -xR else xR
  have hx0 : 0 ≤ xR := by positivity
  have hx94 : x96 ≤ 2 ^ 94 := hx.trans hMax
  have hxLeQ : xR ≤ 1 / 4 := by
    calc (x96 : ℝ) / Q96R ≤ ((2 ^ 94 : Nat) : ℝ) / Q96R :=
          div_le_div_of_nonneg_right (by exact_mod_cast hx94) Q96R_pos.le
      _ = 1 / 4 := by unfold Q96R; norm_num
  have hsAbs : |sR| = xR := by cases xNeg <;> simp [sR, abs_of_nonneg hx0]
  have hsLt1 : |sR| < 1 := by rw [hsAbs]; linarith
  have hsh96 : ∀ a b : Nat, |((Nat.shiftRight (Nat.mul a b) 96 : Nat) : ℝ) / Q96R -
      ((a : ℝ) / Q96R) * ((b : ℝ) / Q96R)| ≤ 1 / Q96R := by
    intro a b
    have h := abs_nat_shiftRight_sub_le (a * b) 96
    have hq : ((2 ^ 96 : Nat) : ℝ) = Q96R := rfl; rw [hq] at h
    have heq : ((Nat.shiftRight (Nat.mul a b) 96 : Nat) : ℝ) / Q96R - ((a : ℝ) / Q96R) * ((b : ℝ) / Q96R) =
        (((Nat.shiftRight (Nat.mul a b) 96 : Nat) : ℝ) - ((a * b : Nat) : ℝ) / Q96R) / Q96R := by
      push_cast; field_simp [Q96R_pos.ne']
    rw [heq, abs_div, abs_of_pos Q96R_pos]
    exact div_le_div_of_nonneg_right h Q96R_pos.le
  unfold log1pSigned96; dsimp only
  by_cases h72 : Nat.ble x96 (Nat.shiftLeft 1 72) = true
  · simp only [h72, ite_true]
    -- Branch 1 (`x96 ≤ 2^72`): 2-term unrolled
    have hx72 : x96 ≤ 2 ^ 72 := by simpa [nat_shiftLeft_mul] using Nat.le_of_ble_eq_true h72
    set halfX2 := Nat.shiftRight (Nat.mul x96 x96) 97
    have hhalfErr : |(halfX2 : ℝ) / Q96R - xR ^ 2 / 2| ≤ 1 / Q96R := by
      have h := abs_nat_shiftRight_sub_le (x96 * x96) 97
      have h97 : ((2 ^ 97 : Nat) : ℝ) = 2 * Q96R := by unfold Q96R; norm_num
      rw [h97] at h
      have heq : (halfX2 : ℝ) / Q96R - xR ^ 2 / 2 =
          ((halfX2 : ℝ) - ((x96 * x96 : Nat) : ℝ) / (2 * Q96R)) / Q96R := by
        dsimp only [xR]; push_cast; field_simp [Q96R_pos.ne']
      rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right h Q96R_pos.le
    have hhalfLe : halfX2 ≤ x96 := by
      dsimp only [halfX2]; rw [nat_shiftRight_div]
      have : x96 * x96 ≤ x96 * 2 ^ 97 := Nat.mul_le_mul_left x96 (hx72.trans (by decide))
      exact (Nat.div_le_div_right this).trans_eq (Nat.mul_div_cancel x96 (Nat.pow_pos (by decide : 0 < 2)))
    have htay := log1p_taylor_bound hsLt1 2
    rw [hsAbs] at htay
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at htay
    have hpoly : |signedQ96Val (if xNeg then (true, Nat.add x96 halfX2) else (false, Nat.sub x96 halfX2)) -
        (0 + (-1 : ℝ) ^ 0 * sR ^ 1 / (0 + 1 : ℝ) + (-1 : ℝ) ^ 1 * sR ^ 2 / (1 + 1 : ℝ))| ≤ 1 / Q96R := by
      cases xNeg
      · simp only [Bool.false_eq_true, ite_false, signedQ96Val, sR]
        rw [show ((Nat.sub x96 halfX2 : Nat) : ℝ) / Q96R = xR - (halfX2 : ℝ) / Q96R by
          change ((x96 - halfX2 : Nat) : ℝ) / Q96R = _; rw [Nat.cast_sub hhalfLe, sub_div]]
        have : xR - (halfX2 : ℝ) / Q96R - (0 + (-1 : ℝ) ^ 0 * xR ^ 1 / (0 + 1 : ℝ) + (-1 : ℝ) ^ 1 * xR ^ 2 / (1 + 1 : ℝ)) =
            -((halfX2 : ℝ) / Q96R - xR ^ 2 / 2) := by ring
        rw [this, abs_neg]; exact hhalfErr
      · simp only [ite_true, signedQ96Val, sR]
        rw [show -(((Nat.add x96 halfX2 : Nat) : ℝ) / Q96R) = -xR - (halfX2 : ℝ) / Q96R by
          change -(((x96 + halfX2 : Nat) : ℝ) / Q96R) = _; push_cast; ring]
        have : -xR - (halfX2 : ℝ) / Q96R - (0 + (-1 : ℝ) ^ 0 * (-xR) ^ 1 / (0 + 1 : ℝ) + (-1 : ℝ) ^ 1 * (-xR) ^ 2 / (1 + 1 : ℝ)) =
            -((halfX2 : ℝ) / Q96R - xR ^ 2 / 2) := by ring
        rw [this, abs_neg]; exact hhalfErr
    have hge : xR ^ 3 / (3 * (1 - xR)) + 4 / Q96R ≤ (log1pSignedErr96 xMax96 : ℝ) / Q96R :=
      log1pSignedErr96_ge_pow3 hx hx72
    rw [abs_sub_comm, show ((2 : Nat) : ℝ) + 1 = 3 by norm_num] at htay
    have htri := abs_sub_le (signedQ96Val (if xNeg then (true, Nat.add x96 halfX2) else (false, Nat.sub x96 halfX2)))
      (0 + (-1 : ℝ) ^ 0 * sR ^ 1 / (0 + 1 : ℝ) + (-1 : ℝ) ^ 1 * sR ^ 2 / (1 + 1 : ℝ)) (Real.log (1 + sR))
    linarith only [htri, hpoly, htay, hge, Q96R_pos]
  · simp only [h72, Bool.false_eq_true, ite_false]
    by_cases h82 : Nat.ble x96 (Nat.shiftLeft 1 82) = true
    · simp only [h82, ite_true]
      -- Branch 2 (`2^72 < x96 ≤ 2^82`): 3-term unrolled
      have hx82 : x96 ≤ 2 ^ 82 := by simpa [nat_shiftLeft_mul] using Nat.le_of_ble_eq_true h82
      have hgt72 : 2 ^ 72 < xMax96 := by
        have : ¬ (x96 ≤ 2 ^ 72) := fun h => h72 (by simpa [nat_shiftLeft_mul] using Nat.ble_eq.mpr h)
        omega
      set x2 := Nat.shiftRight (Nat.mul x96 x96) 96
      set x3 := Nat.shiftRight (Nat.mul x2 x96) 96
      have hx2Err : |(x2 : ℝ) / Q96R - xR ^ 2| ≤ 1 / Q96R := by simpa only [sq] using hsh96 x96 x96
      have hx3Err : |(x3 : ℝ) / Q96R - xR ^ 3| ≤ 2 / Q96R := by
        have h1 : |(x3 : ℝ) / Q96R - ((x2 : ℝ) / Q96R) * xR| ≤ 1 / Q96R := hsh96 x2 x96
        have h2 : |((x2 : ℝ) / Q96R) * xR - xR ^ 3| ≤ 1 / Q96R := by
          rw [show ((x2 : ℝ) / Q96R) * xR - xR ^ 3 = ((x2 : ℝ) / Q96R - xR ^ 2) * xR by ring, abs_mul, abs_of_nonneg hx0]
          calc _ ≤ (1 / Q96R) * (1 / 4) := mul_le_mul hx2Err hxLeQ hx0 (by positivity)
            _ ≤ 1 / Q96R := by linarith only [Q96R_pos]
        linarith only [abs_sub_le ((x3 : ℝ) / Q96R) (((x2 : ℝ) / Q96R) * xR) (xR ^ 3), h1, h2]
      have hhalfErr : |((Nat.shiftRight x2 1 : Nat) : ℝ) / Q96R - xR ^ 2 / 2| ≤ 2 / Q96R := by
        have h1 := abs_nat_shiftRight_sub_le x2 1
        have h2 : |((Nat.shiftRight x2 1 : Nat) : ℝ) / Q96R - (x2 : ℝ) / Q96R / 2| ≤ 1 / Q96R := by
          have : ((Nat.shiftRight x2 1 : Nat) : ℝ) / Q96R - (x2 : ℝ) / Q96R / 2 =
              (((Nat.shiftRight x2 1 : Nat) : ℝ) - (x2 : ℝ) / ((2 ^ 1 : Nat) : ℝ)) / Q96R := by norm_num; ring
          rw [this, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right h1 Q96R_pos.le
        have h3 : |(x2 : ℝ) / Q96R / 2 - xR ^ 2 / 2| ≤ 1 / Q96R := by
          rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        linarith [abs_sub_le (((Nat.shiftRight x2 1 : Nat) : ℝ) / Q96R) ((x2 : ℝ) / Q96R / 2) (xR ^ 2 / 2)]
      have hthirdErr : |((Nat.div x3 3 : Nat) : ℝ) / Q96R - xR ^ 3 / 3| ≤ 2 / Q96R := by
        have h1 := abs_nat_div_sub_le x3 3 (by decide)
        have h2 : |((Nat.div x3 3 : Nat) : ℝ) / Q96R - (x3 : ℝ) / Q96R / 3| ≤ 1 / Q96R := by
          have : ((Nat.div x3 3 : Nat) : ℝ) / Q96R - (x3 : ℝ) / Q96R / 3 =
              (((Nat.div x3 3 : Nat) : ℝ) - (x3 : ℝ) / ((3 : Nat) : ℝ)) / Q96R := by norm_num; ring
          rw [this, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right h1 Q96R_pos.le
        have h3 : |(x3 : ℝ) / Q96R / 3 - xR ^ 3 / 3| ≤ 1 / Q96R := by
          rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
        linarith [abs_sub_le (((Nat.div x3 3 : Nat) : ℝ) / Q96R) ((x3 : ℝ) / Q96R / 3) (xR ^ 3 / 3)]
      have hhalfLe : Nat.shiftRight x2 1 ≤ x96 := by
        have hx2Le : x2 ≤ x96 := by
          dsimp only [x2]; rw [nat_shiftRight_div]
          have : x96 * x96 ≤ x96 * 2 ^ 96 := Nat.mul_le_mul_left x96 (hx82.trans (by decide))
          exact (Nat.div_le_div_right this).trans_eq (Nat.mul_div_cancel x96 (Nat.pow_pos (by decide : 0 < 2)))
        rw [nat_shiftRight_div]; omega
      have htay := log1p_taylor_bound hsLt1 3
      rw [hsAbs] at htay
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at htay
      have hpoly : |signedQ96Val (if xNeg then (true, Nat.add (Nat.add x96 (Nat.shiftRight x2 1)) (Nat.div x3 3))
            else (false, Nat.add (Nat.sub x96 (Nat.shiftRight x2 1)) (Nat.div x3 3))) -
          (0 + (-1 : ℝ) ^ 0 * sR ^ 1 / (0 + 1 : ℝ) + (-1 : ℝ) ^ 1 * sR ^ 2 / (1 + 1 : ℝ) +
            (-1 : ℝ) ^ 2 * sR ^ 3 / (2 + 1 : ℝ))| ≤ 4 / Q96R := by
        cases xNeg
        · simp only [Bool.false_eq_true, ite_false, signedQ96Val, sR]
          have hcast : ((Nat.add (Nat.sub x96 (Nat.shiftRight x2 1)) (Nat.div x3 3) : Nat) : ℝ) / Q96R =
              xR - ((Nat.shiftRight x2 1 : Nat) : ℝ) / Q96R + ((Nat.div x3 3 : Nat) : ℝ) / Q96R := by
            change ((x96 - Nat.shiftRight x2 1 + Nat.div x3 3 : Nat) : ℝ) / Q96R = _
            rw [Nat.cast_add, Nat.cast_sub hhalfLe]; ring
          rw [hcast]
          have hsp : (xR - ((Nat.shiftRight x2 1 : Nat) : ℝ) / Q96R + ((Nat.div x3 3 : Nat) : ℝ) / Q96R) -
              (0 + (-1 : ℝ) ^ 0 * xR ^ 1 / (0 + 1 : ℝ) + (-1 : ℝ) ^ 1 * xR ^ 2 / (1 + 1 : ℝ) +
                (-1 : ℝ) ^ 2 * xR ^ 3 / (2 + 1 : ℝ)) =
              -(((Nat.shiftRight x2 1 : Nat) : ℝ) / Q96R - xR ^ 2 / 2) +
              (((Nat.div x3 3 : Nat) : ℝ) / Q96R - xR ^ 3 / 3) := by ring
          rw [hsp]
          calc _ ≤ |-(((Nat.shiftRight x2 1 : Nat) : ℝ) / Q96R - xR ^ 2 / 2)| +
                    |((Nat.div x3 3 : Nat) : ℝ) / Q96R - xR ^ 3 / 3| := abs_add_le _ _
            _ = |((Nat.shiftRight x2 1 : Nat) : ℝ) / Q96R - xR ^ 2 / 2| +
                |((Nat.div x3 3 : Nat) : ℝ) / Q96R - xR ^ 3 / 3| := by rw [abs_neg]
            _ ≤ 2 / Q96R + 2 / Q96R := add_le_add hhalfErr hthirdErr
            _ = 4 / Q96R := by ring
        · simp only [ite_true, signedQ96Val, sR]
          have hcast : -(((Nat.add (Nat.add x96 (Nat.shiftRight x2 1)) (Nat.div x3 3) : Nat) : ℝ) / Q96R) =
              -xR - ((Nat.shiftRight x2 1 : Nat) : ℝ) / Q96R - ((Nat.div x3 3 : Nat) : ℝ) / Q96R := by
            change -(((x96 + Nat.shiftRight x2 1 + Nat.div x3 3 : Nat) : ℝ) / Q96R) = _; push_cast; ring
          rw [hcast]
          have hsp : (-xR - ((Nat.shiftRight x2 1 : Nat) : ℝ) / Q96R - ((Nat.div x3 3 : Nat) : ℝ) / Q96R) -
              (0 + (-1 : ℝ) ^ 0 * (-xR) ^ 1 / (0 + 1 : ℝ) + (-1 : ℝ) ^ 1 * (-xR) ^ 2 / (1 + 1 : ℝ) +
                (-1 : ℝ) ^ 2 * (-xR) ^ 3 / (2 + 1 : ℝ)) =
              -(((Nat.shiftRight x2 1 : Nat) : ℝ) / Q96R - xR ^ 2 / 2) -
              (((Nat.div x3 3 : Nat) : ℝ) / Q96R - xR ^ 3 / 3) := by ring
          rw [hsp]
          calc _ ≤ |-(((Nat.shiftRight x2 1 : Nat) : ℝ) / Q96R - xR ^ 2 / 2)| +
                    |((Nat.div x3 3 : Nat) : ℝ) / Q96R - xR ^ 3 / 3| := abs_sub _ _
            _ = |((Nat.shiftRight x2 1 : Nat) : ℝ) / Q96R - xR ^ 2 / 2| +
                |((Nat.div x3 3 : Nat) : ℝ) / Q96R - xR ^ 3 / 3| := by rw [abs_neg]
            _ ≤ 2 / Q96R + 2 / Q96R := add_le_add hhalfErr hthirdErr
            _ = 4 / Q96R := by ring
      have hge : xR ^ 4 / (4 * (1 - xR)) + 12 / Q96R ≤ (log1pSignedErr96 xMax96 : ℝ) / Q96R :=
        log1pSignedErr96_ge_pow4 hx hx82 hgt72
      rw [abs_sub_comm, show (3 : ℝ) + 1 = 4 by norm_num] at htay
      change |(0 + (-1 : ℝ) ^ 0 * sR ^ 1 / (0 + 1 : ℝ) + (-1 : ℝ) ^ 1 * sR ^ 2 / (1 + 1 : ℝ) +
          (-1 : ℝ) ^ 2 * sR ^ 3 / (2 + 1 : ℝ)) - Real.log (1 + sR)| ≤ xR ^ 4 / (4 * (1 - xR)) at htay
      have htri := abs_sub_le (signedQ96Val (if xNeg then (true, Nat.add (Nat.add x96 (Nat.shiftRight x2 1)) (Nat.div x3 3))
            else (false, Nat.add (Nat.sub x96 (Nat.shiftRight x2 1)) (Nat.div x3 3))))
        (0 + (-1 : ℝ) ^ 0 * sR ^ 1 / (0 + 1 : ℝ) + (-1 : ℝ) ^ 1 * sR ^ 2 / (1 + 1 : ℝ) +
          (-1 : ℝ) ^ 2 * sR ^ 3 / (2 + 1 : ℝ)) (Real.log (1 + sR))
      linarith only [htri, hpoly, htay, hge, Q96R_pos]
    · simp only [h82, Bool.false_eq_true, ite_false]
      by_cases h87 : Nat.ble x96 (Nat.shiftLeft 1 87) = true
      · simp only [h87, ite_true]
        -- Branch 3 (`2^82 < x96 ≤ 2^87`): 5-term unrolled
        have hx87 : x96 ≤ 2 ^ 87 := by simpa [nat_shiftLeft_mul] using Nat.le_of_ble_eq_true h87
        have hgt82 : 2 ^ 82 < xMax96 := by
          have : ¬ (x96 ≤ 2 ^ 82) := fun h => h82 (by simpa [nat_shiftLeft_mul] using Nat.ble_eq.mpr h)
          omega
        set x2 := Nat.shiftRight (Nat.mul x96 x96) 96
        set x3 := Nat.shiftRight (Nat.mul x2 x96) 96
        set x4 := Nat.shiftRight (Nat.mul x2 x2) 96
        set x5 := Nat.shiftRight (Nat.mul x4 x96) 96
        have hx2Err : |(x2 : ℝ) / Q96R - xR ^ 2| ≤ 1 / Q96R := by simpa only [sq] using hsh96 x96 x96
        have hx2Le : (x2 : ℝ) / Q96R ≤ 1 / 4 := by
          have h1 : (x2 : ℝ) / Q96R ≤ xR ^ 2 := by simpa only [sq] using mul_shiftRight96_le x96 x96
          exact h1.trans ((pow_le_pow_left₀ hx0 hxLeQ 2).trans (by norm_num))
        have hx3Err : |(x3 : ℝ) / Q96R - xR ^ 3| ≤ 2 / Q96R := by
          have h1 : |(x3 : ℝ) / Q96R - ((x2 : ℝ) / Q96R) * xR| ≤ 1 / Q96R := hsh96 x2 x96
          have h2 : |((x2 : ℝ) / Q96R) * xR - xR ^ 3| ≤ 1 / Q96R := by
            rw [show ((x2 : ℝ) / Q96R) * xR - xR ^ 3 = ((x2 : ℝ) / Q96R - xR ^ 2) * xR by ring, abs_mul, abs_of_nonneg hx0]
            calc _ ≤ (1 / Q96R) * (1 / 4) := mul_le_mul hx2Err hxLeQ hx0 (by positivity)
              _ ≤ 1 / Q96R := by linarith only [Q96R_pos]
          linarith only [abs_sub_le ((x3 : ℝ) / Q96R) (((x2 : ℝ) / Q96R) * xR) (xR ^ 3), h1, h2]
        have hx4Err : |(x4 : ℝ) / Q96R - xR ^ 4| ≤ 2 / Q96R := by
          have h1 : |(x4 : ℝ) / Q96R - ((x2 : ℝ) / Q96R) ^ 2| ≤ 1 / Q96R := by simpa only [sq] using hsh96 x2 x2
          have h2 : |((x2 : ℝ) / Q96R) ^ 2 - xR ^ 4| ≤ 1 / Q96R := by
            rw [show ((x2 : ℝ) / Q96R) ^ 2 - xR ^ 4 = ((x2 : ℝ) / Q96R - xR ^ 2) * ((x2 : ℝ) / Q96R + xR ^ 2) by ring, abs_mul]
            have hsum : |(x2 : ℝ) / Q96R + xR ^ 2| ≤ 1 := by
              rw [abs_of_nonneg (by positivity)]
              have : xR ^ 2 ≤ 1 / 4 := (pow_le_pow_left₀ hx0 hxLeQ 2).trans (by norm_num)
              linarith only [hx2Le, this]
            calc _ ≤ (1 / Q96R) * 1 := mul_le_mul hx2Err hsum (abs_nonneg _) (by positivity)
              _ = 1 / Q96R := mul_one _
          linarith only [abs_sub_le ((x4 : ℝ) / Q96R) (((x2 : ℝ) / Q96R) ^ 2) (xR ^ 4), h1, h2]
        have hx5Err : |(x5 : ℝ) / Q96R - xR ^ 5| ≤ 2 / Q96R := by
          have h1 : |(x5 : ℝ) / Q96R - ((x4 : ℝ) / Q96R) * xR| ≤ 1 / Q96R := hsh96 x4 x96
          have h2 : |((x4 : ℝ) / Q96R) * xR - xR ^ 5| ≤ 1 / Q96R := by
            rw [show ((x4 : ℝ) / Q96R) * xR - xR ^ 5 = ((x4 : ℝ) / Q96R - xR ^ 4) * xR by ring, abs_mul, abs_of_nonneg hx0]
            calc _ ≤ (2 / Q96R) * (1 / 4) := mul_le_mul hx4Err hxLeQ hx0 (by positivity)
              _ ≤ 1 / Q96R := by linarith only [Q96R_pos]
          linarith only [abs_sub_le ((x5 : ℝ) / Q96R) (((x4 : ℝ) / Q96R) * xR) (xR ^ 5), h1, h2]
        have h2Err : |((Nat.shiftRight x2 1 : Nat) : ℝ) / Q96R - xR ^ 2 / 2| ≤ 2 / Q96R := by
          have h1 := abs_nat_shiftRight_sub_le x2 1
          have h2 : |((Nat.shiftRight x2 1 : Nat) : ℝ) / Q96R - (x2 : ℝ) / Q96R / 2| ≤ 1 / Q96R := by
            have : ((Nat.shiftRight x2 1 : Nat) : ℝ) / Q96R - (x2 : ℝ) / Q96R / 2 =
                (((Nat.shiftRight x2 1 : Nat) : ℝ) - (x2 : ℝ) / ((2 ^ 1 : Nat) : ℝ)) / Q96R := by norm_num; ring
            rw [this, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right h1 Q96R_pos.le
          have h3 : |(x2 : ℝ) / Q96R / 2 - xR ^ 2 / 2| ≤ 1 / Q96R := by
            rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
          linarith [abs_sub_le (((Nat.shiftRight x2 1 : Nat) : ℝ) / Q96R) ((x2 : ℝ) / Q96R / 2) (xR ^ 2 / 2)]
        have h3Err : |((Nat.div x3 3 : Nat) : ℝ) / Q96R - xR ^ 3 / 3| ≤ 2 / Q96R := by
          have h1 := abs_nat_div_sub_le x3 3 (by decide)
          have h2 : |((Nat.div x3 3 : Nat) : ℝ) / Q96R - (x3 : ℝ) / Q96R / 3| ≤ 1 / Q96R := by
            have : ((Nat.div x3 3 : Nat) : ℝ) / Q96R - (x3 : ℝ) / Q96R / 3 =
                (((Nat.div x3 3 : Nat) : ℝ) - (x3 : ℝ) / ((3 : Nat) : ℝ)) / Q96R := by norm_num; ring
            rw [this, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right h1 Q96R_pos.le
          have h3 : |(x3 : ℝ) / Q96R / 3 - xR ^ 3 / 3| ≤ 1 / Q96R := by
            rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
          linarith [abs_sub_le (((Nat.div x3 3 : Nat) : ℝ) / Q96R) ((x3 : ℝ) / Q96R / 3) (xR ^ 3 / 3)]
        have h4Err : |((Nat.shiftRight x4 2 : Nat) : ℝ) / Q96R - xR ^ 4 / 4| ≤ 2 / Q96R := by
          have h1 := abs_nat_shiftRight_sub_le x4 2
          have h2 : |((Nat.shiftRight x4 2 : Nat) : ℝ) / Q96R - (x4 : ℝ) / Q96R / 4| ≤ 1 / Q96R := by
            have : ((Nat.shiftRight x4 2 : Nat) : ℝ) / Q96R - (x4 : ℝ) / Q96R / 4 =
                (((Nat.shiftRight x4 2 : Nat) : ℝ) - (x4 : ℝ) / ((2 ^ 2 : Nat) : ℝ)) / Q96R := by norm_num; ring
            rw [this, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right h1 Q96R_pos.le
          have h3 : |(x4 : ℝ) / Q96R / 4 - xR ^ 4 / 4| ≤ 1 / Q96R := by
            rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
          linarith [abs_sub_le (((Nat.shiftRight x4 2 : Nat) : ℝ) / Q96R) ((x4 : ℝ) / Q96R / 4) (xR ^ 4 / 4)]
        have h5Err : |((Nat.div x5 5 : Nat) : ℝ) / Q96R - xR ^ 5 / 5| ≤ 2 / Q96R := by
          have h1 := abs_nat_div_sub_le x5 5 (by decide)
          have h2 : |((Nat.div x5 5 : Nat) : ℝ) / Q96R - (x5 : ℝ) / Q96R / 5| ≤ 1 / Q96R := by
            have : ((Nat.div x5 5 : Nat) : ℝ) / Q96R - (x5 : ℝ) / Q96R / 5 =
                (((Nat.div x5 5 : Nat) : ℝ) - (x5 : ℝ) / ((5 : Nat) : ℝ)) / Q96R := by norm_num; ring
            rw [this, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right h1 Q96R_pos.le
          have h3 : |(x5 : ℝ) / Q96R / 5 - xR ^ 5 / 5| ≤ 1 / Q96R := by
            rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5)]; linarith
          linarith [abs_sub_le (((Nat.div x5 5 : Nat) : ℝ) / Q96R) ((x5 : ℝ) / Q96R / 5) (xR ^ 5 / 5)]
        have hx2LeN : x2 ≤ x96 := by
          dsimp only [x2]; rw [nat_shiftRight_div]
          have : x96 * x96 ≤ x96 * 2 ^ 96 := Nat.mul_le_mul_left x96 (hx87.trans (by decide))
          exact (Nat.div_le_div_right this).trans_eq (Nat.mul_div_cancel x96 (Nat.pow_pos (by decide : 0 < 2)))
        have hhalfLe : Nat.shiftRight x2 1 ≤ x96 := by rw [nat_shiftRight_div]; omega
        have hx4LeN : x4 ≤ x2 := by
          dsimp only [x4]; rw [nat_shiftRight_div]
          have : x2 * x2 ≤ x2 * 2 ^ 96 := Nat.mul_le_mul_left x2 (hx2LeN.trans (hx87.trans (by decide)))
          exact (Nat.div_le_div_right this).trans_eq (Nat.mul_div_cancel x2 (Nat.pow_pos (by decide : 0 < 2)))
        have hsub4Le : Nat.shiftRight x4 2 ≤ x96 - Nat.shiftRight x2 1 + Nat.div x3 3 := by
          have h1 : Nat.shiftRight x4 2 ≤ x2 / 4 := by rw [nat_shiftRight_div]; omega
          have h2 : Nat.shiftRight x2 1 = x2 / 2 := by rw [nat_shiftRight_div]; rfl
          omega
        have htay := log1p_taylor_bound hsLt1 5
        rw [hsAbs] at htay
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at htay
        set res5 := if xNeg then
            (true, Nat.add (Nat.add (Nat.add (Nat.add x96 (Nat.shiftRight x2 1)) (Nat.div x3 3))
              (Nat.shiftRight x4 2)) (Nat.div x5 5))
          else
            (false, Nat.add (Nat.sub (Nat.add (Nat.sub x96 (Nat.shiftRight x2 1)) (Nat.div x3 3))
              (Nat.shiftRight x4 2)) (Nat.div x5 5))
        have hpoly : |signedQ96Val res5 -
            (0 + (-1 : ℝ) ^ 0 * sR ^ 1 / (0 + 1 : ℝ) + (-1 : ℝ) ^ 1 * sR ^ 2 / (1 + 1 : ℝ) +
              (-1 : ℝ) ^ 2 * sR ^ 3 / (2 + 1 : ℝ) + (-1 : ℝ) ^ 3 * sR ^ 4 / (3 + 1 : ℝ) +
              (-1 : ℝ) ^ 4 * sR ^ 5 / (4 + 1 : ℝ))| ≤ 8 / Q96R := by
          cases xNeg
          · simp only [res5, Bool.false_eq_true, ite_false, signedQ96Val, sR]
            have hcast : ((Nat.add (Nat.sub (Nat.add (Nat.sub x96 (Nat.shiftRight x2 1)) (Nat.div x3 3))
                (Nat.shiftRight x4 2)) (Nat.div x5 5) : Nat) : ℝ) / Q96R =
                xR - ((Nat.shiftRight x2 1 : Nat) : ℝ) / Q96R + ((Nat.div x3 3 : Nat) : ℝ) / Q96R -
                ((Nat.shiftRight x4 2 : Nat) : ℝ) / Q96R + ((Nat.div x5 5 : Nat) : ℝ) / Q96R := by
              change (((x96 - Nat.shiftRight x2 1 + Nat.div x3 3) - Nat.shiftRight x4 2 + Nat.div x5 5 : Nat) : ℝ) / Q96R = _
              rw [Nat.cast_add, Nat.cast_sub hsub4Le, Nat.cast_add, Nat.cast_sub hhalfLe]; ring
            rw [hcast]
            have hsp : (xR - ((Nat.shiftRight x2 1 : Nat) : ℝ) / Q96R + ((Nat.div x3 3 : Nat) : ℝ) / Q96R -
                ((Nat.shiftRight x4 2 : Nat) : ℝ) / Q96R + ((Nat.div x5 5 : Nat) : ℝ) / Q96R) -
                (0 + (-1 : ℝ) ^ 0 * xR ^ 1 / (0 + 1 : ℝ) + (-1 : ℝ) ^ 1 * xR ^ 2 / (1 + 1 : ℝ) +
                  (-1 : ℝ) ^ 2 * xR ^ 3 / (2 + 1 : ℝ) + (-1 : ℝ) ^ 3 * xR ^ 4 / (3 + 1 : ℝ) +
                  (-1 : ℝ) ^ 4 * xR ^ 5 / (4 + 1 : ℝ)) =
                (-(((Nat.shiftRight x2 1 : Nat) : ℝ) / Q96R - xR ^ 2 / 2) +
                  (((Nat.div x3 3 : Nat) : ℝ) / Q96R - xR ^ 3 / 3)) +
                (-(((Nat.shiftRight x4 2 : Nat) : ℝ) / Q96R - xR ^ 4 / 4) +
                  (((Nat.div x5 5 : Nat) : ℝ) / Q96R - xR ^ 5 / 5)) := by ring
            rw [hsp]
            refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))).trans ?_
            simp only [abs_neg]; linarith
          · simp only [res5, ite_true, signedQ96Val, sR]
            have hcast : -(((Nat.add (Nat.add (Nat.add (Nat.add x96 (Nat.shiftRight x2 1)) (Nat.div x3 3))
                (Nat.shiftRight x4 2)) (Nat.div x5 5) : Nat) : ℝ) / Q96R) =
                -xR - ((Nat.shiftRight x2 1 : Nat) : ℝ) / Q96R - ((Nat.div x3 3 : Nat) : ℝ) / Q96R -
                ((Nat.shiftRight x4 2 : Nat) : ℝ) / Q96R - ((Nat.div x5 5 : Nat) : ℝ) / Q96R := by
              change -(((x96 + Nat.shiftRight x2 1 + Nat.div x3 3 + Nat.shiftRight x4 2 + Nat.div x5 5 : Nat) : ℝ) / Q96R) = _
              push_cast; ring
            rw [hcast]
            have hsp : (-xR - ((Nat.shiftRight x2 1 : Nat) : ℝ) / Q96R - ((Nat.div x3 3 : Nat) : ℝ) / Q96R -
                ((Nat.shiftRight x4 2 : Nat) : ℝ) / Q96R - ((Nat.div x5 5 : Nat) : ℝ) / Q96R) -
                (0 + (-1 : ℝ) ^ 0 * (-xR) ^ 1 / (0 + 1 : ℝ) + (-1 : ℝ) ^ 1 * (-xR) ^ 2 / (1 + 1 : ℝ) +
                  (-1 : ℝ) ^ 2 * (-xR) ^ 3 / (2 + 1 : ℝ) + (-1 : ℝ) ^ 3 * (-xR) ^ 4 / (3 + 1 : ℝ) +
                  (-1 : ℝ) ^ 4 * (-xR) ^ 5 / (4 + 1 : ℝ)) =
                (-(((Nat.shiftRight x2 1 : Nat) : ℝ) / Q96R - xR ^ 2 / 2) -
                  (((Nat.div x3 3 : Nat) : ℝ) / Q96R - xR ^ 3 / 3)) +
                (-(((Nat.shiftRight x4 2 : Nat) : ℝ) / Q96R - xR ^ 4 / 4) -
                  (((Nat.div x5 5 : Nat) : ℝ) / Q96R - xR ^ 5 / 5)) := by ring
            rw [hsp]
            refine ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) (abs_sub _ _))).trans ?_
            simp only [abs_neg]; linarith
        have hge : xR ^ 6 / (6 * (1 - xR)) + 24 / Q96R ≤ (log1pSignedErr96 xMax96 : ℝ) / Q96R :=
          log1pSignedErr96_ge_pow6 hx hx87 hgt82
        rw [abs_sub_comm, show (5 : ℝ) + 1 = 6 by norm_num] at htay
        change |(0 + (-1 : ℝ) ^ 0 * sR ^ 1 / (0 + 1 : ℝ) + (-1 : ℝ) ^ 1 * sR ^ 2 / (1 + 1 : ℝ) +
            (-1 : ℝ) ^ 2 * sR ^ 3 / (2 + 1 : ℝ) + (-1 : ℝ) ^ 3 * sR ^ 4 / (3 + 1 : ℝ) +
            (-1 : ℝ) ^ 4 * sR ^ 5 / (4 + 1 : ℝ)) - Real.log (1 + sR)| ≤ xR ^ 6 / (6 * (1 - xR)) at htay
        have htri := abs_sub_le (signedQ96Val res5)
          (0 + (-1 : ℝ) ^ 0 * sR ^ 1 / (0 + 1 : ℝ) + (-1 : ℝ) ^ 1 * sR ^ 2 / (1 + 1 : ℝ) +
            (-1 : ℝ) ^ 2 * sR ^ 3 / (2 + 1 : ℝ) + (-1 : ℝ) ^ 3 * sR ^ 4 / (3 + 1 : ℝ) +
            (-1 : ℝ) ^ 4 * sR ^ 5 / (4 + 1 : ℝ)) (Real.log (1 + sR))
        linarith only [htri, hpoly, htay, hge, Q96R_pos]
      · simp only [h87, Bool.false_eq_true, ite_false]
        -- Branch 4 & 5 (`2^87 < x96 ≤ 2^94`): `log1mPosAux` / `log1pPosAux` with 10 or 24 steps
        have hgt87 : 2 ^ 87 < xMax96 := by
          have : ¬ (x96 ≤ 2 ^ 87) := fun h => h87 (by simpa [nat_shiftLeft_mul] using Nat.ble_eq.mpr h)
          omega
        have hstepBound : ∀ (steps : Nat),
            ((3 * (steps : ℝ)) / Q96R + xR ^ (steps + 1) / ((steps + 1 : ℝ) * (1 - xR)) ≤
              (log1pSignedErr96 xMax96 : ℝ) / Q96R) →
            |signedQ96Val (if xNeg then (true, log1mPosAux x96 steps 1 x96 0)
                else (false, log1pPosAux x96 steps 1 x96 0)) - Real.log (1 + sR)| ≤
              (log1pSignedErr96 xMax96 : ℝ) / Q96R := by
          intro steps hbd
          have htay := log1p_taylor_bound hsLt1 steps
          rw [hsAbs] at htay
          rw [abs_sub_comm] at htay
          have hpoly : |signedQ96Val (if xNeg then (true, log1mPosAux x96 steps 1 x96 0)
                else (false, log1pPosAux x96 steps 1 x96 0)) -
              ∑ j ∈ range steps, (-1 : ℝ) ^ j * sR ^ (j + 1) / (j + 1 : ℝ)| ≤ (3 * (steps : ℝ)) / Q96R := by
            cases xNeg
            · simp only [Bool.false_eq_true, ite_false, signedQ96Val, sR]
              have h := log1pPosAux_spec hx94 steps 1 x96 0 (by omega) (by omega)
                (by rw [pow_one, mul_div_cancel₀ _ Q96R_pos.ne', sub_self, abs_zero]; norm_num) (by simp)
              simpa only [Nat.sub_self, zero_add] using h
            · simp only [ite_true, signedQ96Val, sR]
              have h := log1mPosAux_spec hx94 steps 1 x96 0 (by omega)
                (by rw [pow_one, mul_div_cancel₀ _ Q96R_pos.ne', sub_self, abs_zero]; norm_num) (by simp)
              simpa only [Nat.sub_self, zero_add] using h
          linarith [abs_sub_le (signedQ96Val (if xNeg then (true, log1mPosAux x96 steps 1 x96 0)
                else (false, log1pPosAux x96 steps 1 x96 0)))
            (∑ j ∈ range steps, (-1 : ℝ) ^ j * sR ^ (j + 1) / (j + 1 : ℝ)) (Real.log (1 + sR))]
        have hErrGe41 : ((Nat.add (Nat.shiftLeft 1 41) 128 : Nat) : ℝ) / Q96R ≤ (log1pSignedErr96 xMax96 : ℝ) / Q96R := by
          unfold log1pSignedErr96; dsimp only
          have hnot72 : Nat.ble xMax96 (Nat.shiftLeft 1 72) = false :=
            Bool.eq_false_iff.mpr fun h => by have := Nat.le_of_ble_eq_true h; simp [nat_shiftLeft_mul] at this; omega
          have hnot82 : Nat.ble xMax96 (Nat.shiftLeft 1 82) = false :=
            Bool.eq_false_iff.mpr fun h => by have := Nat.le_of_ble_eq_true h; simp [nat_shiftLeft_mul] at this; omega
          have hnot87 : Nat.ble xMax96 (Nat.shiftLeft 1 87) = false :=
            Bool.eq_false_iff.mpr fun h => by have := Nat.le_of_ble_eq_true h; simp [nat_shiftLeft_mul] at this; omega
          simp only [hnot72, hnot82, hnot87, Bool.false_eq_true, ite_false]
          split_ifs
          · exact le_rfl
          · exact div_le_div_of_nonneg_right (by exact_mod_cast (by decide : Nat.add (Nat.shiftLeft 1 41) 128 ≤ Nat.add (Nat.shiftLeft 1 43) 256)) Q96R_pos.le
        by_cases h90 : Nat.ble x96 (Nat.shiftLeft 1 90) = true
        · simp only [h90, ite_true]
          apply hstepBound 10
          have hx90 : xR ≤ 1 / 64 := by
            have h90' : x96 ≤ 2 ^ 90 := by simpa [nat_shiftLeft_mul] using Nat.le_of_ble_eq_true h90
            calc (x96 : ℝ) / Q96R ≤ ((2 ^ 90 : Nat) : ℝ) / Q96R :=
                  div_le_div_of_nonneg_right (by exact_mod_cast h90') Q96R_pos.le
              _ = 1 / 64 := by unfold Q96R; norm_num
          have h1m : (1 : ℝ) - 1 / 64 ≤ 1 - xR := by linarith only [hx90]
          have h1 : (3 * (10 : ℝ)) / Q96R + xR ^ (10 + 1) / ((10 + 1 : ℝ) * (1 - xR)) ≤
              (3 * (10 : ℝ)) / Q96R + (1 / 64 : ℝ) ^ (10 + 1) / ((10 + 1 : ℝ) * (1 - 1 / 64)) :=
            add_le_add le_rfl (div_le_div₀ (by positivity) (pow_le_pow_left₀ hx0 hx90 (10 + 1)) (by norm_num)
              (mul_le_mul_of_nonneg_left h1m (by norm_num)))
          have h2 : (3 * (10 : ℝ)) / Q96R + (1 / 64 : ℝ) ^ (10 + 1) / ((10 + 1 : ℝ) * (1 - 1 / 64)) ≤
              ((Nat.add (Nat.shiftLeft 1 41) 128 : Nat) : ℝ) / Q96R := by rw [nat_add_eq, nat_shiftLeft_mul]; unfold Q96R; norm_num
          exact (h1.trans h2).trans hErrGe41
        · simp only [h90, Bool.false_eq_true, ite_false]
          apply hstepBound 24
          have hgt90 : 2 ^ 90 < xMax96 := by
            have : ¬ (x96 ≤ 2 ^ 90) := fun h => h90 (by simpa [nat_shiftLeft_mul] using Nat.ble_eq.mpr h)
            omega
          have hErr43 : log1pSignedErr96 xMax96 = Nat.add (Nat.shiftLeft 1 43) 256 := by
            unfold log1pSignedErr96; dsimp only
            have hnot72 : Nat.ble xMax96 (Nat.shiftLeft 1 72) = false :=
              Bool.eq_false_iff.mpr fun h => by have := Nat.le_of_ble_eq_true h; simp [nat_shiftLeft_mul] at this; omega
            have hnot82 : Nat.ble xMax96 (Nat.shiftLeft 1 82) = false :=
              Bool.eq_false_iff.mpr fun h => by have := Nat.le_of_ble_eq_true h; simp [nat_shiftLeft_mul] at this; omega
            have hnot87 : Nat.ble xMax96 (Nat.shiftLeft 1 87) = false :=
              Bool.eq_false_iff.mpr fun h => by have := Nat.le_of_ble_eq_true h; simp [nat_shiftLeft_mul] at this; omega
            have hnot90 : Nat.ble xMax96 (Nat.shiftLeft 1 90) = false :=
              Bool.eq_false_iff.mpr fun h => by have := Nat.le_of_ble_eq_true h; simp [nat_shiftLeft_mul] at this; omega
            simp only [hnot72, hnot82, hnot87, hnot90, Bool.false_eq_true, ite_false]
          rw [hErr43]
          have h1m : (1 : ℝ) - 1 / 4 ≤ 1 - xR := by linarith only [hxLeQ]
          have h1 : (3 * (24 : ℝ)) / Q96R + xR ^ (24 + 1) / ((24 + 1 : ℝ) * (1 - xR)) ≤
              (3 * (24 : ℝ)) / Q96R + (1 / 4 : ℝ) ^ (24 + 1) / ((24 + 1 : ℝ) * (1 - 1 / 4)) :=
            add_le_add le_rfl (div_le_div₀ (by positivity) (pow_le_pow_left₀ hx0 hxLeQ (24 + 1)) (by norm_num)
              (mul_le_mul_of_nonneg_left h1m (by norm_num)))
          have h2 : (3 * (24 : ℝ)) / Q96R + (1 / 4 : ℝ) ^ (24 + 1) / ((24 + 1 : ℝ) * (1 - 1 / 4)) ≤
              ((Nat.add (Nat.shiftLeft 1 43) 256 : Nat) : ℝ) / Q96R := by rw [nat_add_eq, nat_shiftLeft_mul]; unfold Q96R; norm_num
          exact h1.trans h2

private theorem arctan96Aux_spec {x96 : Nat} (hx : x96 ≤ 2 ^ 89) :
    let x2 := Nat.shiftRight (Nat.mul x96 x96) 96
    ∀ (rem k p acc : Nat),
      (k % 2 = 1 → p / (2 * k + 1) ≤ acc) →
      |(p : ℝ) - Q96R * ((x96 : ℝ) / Q96R) ^ (2 * k + 1)| ≤ 2 →
      |((acc : ℝ) / Q96R) - ∑ i ∈ range k, (-1 : ℝ) ^ i * ((x96 : ℝ) / Q96R) ^ (2 * i + 1) / (2 * i + 1 : ℝ)| ≤
        (3 * (k : ℝ)) / Q96R →
      |((arctan96Aux x2 rem k p acc : ℝ) / Q96R) -
        ∑ i ∈ range (k + rem), (-1 : ℝ) ^ i * ((x96 : ℝ) / Q96R) ^ (2 * i + 1) / (2 * i + 1 : ℝ)| ≤
        (3 * ((k + rem : Nat) : ℝ)) / Q96R := by
  intro x2 rem
  induction rem with
  | zero => intro k p acc _ _ hacc; simpa [arctan96Aux] using hacc
  | succ rem ih =>
    intro k p acc hodd hp hacc
    unfold arctan96Aux; dsimp only
    set xR : ℝ := (x96 : ℝ) / Q96R
    change |(p : ℝ) - Q96R * xR ^ (2 * k + 1)| ≤ 2 at hp
    change |((acc : ℝ) / Q96R) - ∑ i ∈ range k, (-1 : ℝ) ^ i * xR ^ (2 * i + 1) / (2 * i + 1 : ℝ)| ≤ (3 * (k : ℝ)) / Q96R at hacc
    have hx0 : 0 ≤ xR := by positivity
    have hxLe : xR ≤ 1 / 128 := by
      calc (x96 : ℝ) / Q96R ≤ ((2 ^ 89 : Nat) : ℝ) / Q96R :=
            div_le_div_of_nonneg_right (by exact_mod_cast hx) Q96R_pos.le
        _ = 1 / 128 := by unfold Q96R; norm_num
    have hx2Err : |(x2 : ℝ) / Q96R - xR ^ 2| ≤ 1 / Q96R := by
      have h := abs_nat_shiftRight_sub_le (x96 * x96) 96
      have hq : ((2 ^ 96 : Nat) : ℝ) = Q96R := rfl; rw [hq] at h
      have heq : (x2 : ℝ) / Q96R - xR ^ 2 = ((x2 : ℝ) - ((x96 * x96 : Nat) : ℝ) / Q96R) / Q96R := by
        dsimp only [xR]; push_cast; field_simp [Q96R_pos.ne']
      rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right h Q96R_pos.le
    have hx2LeN : x2 ≤ 2 ^ 96 := by
      dsimp only [x2]; rw [nat_shiftRight_div]
      have : x96 * x96 ≤ 2 ^ 89 * 2 ^ 89 := Nat.mul_le_mul hx hx
      exact (Nat.div_le_div_right this).trans (by decide)
    set p' := Nat.shiftRight (Nat.mul p x2) 96
    set term := Nat.div p (Nat.add (Nat.mul 2 k) 1)
    have hp'Err : |(p' : ℝ) - Q96R * xR ^ (2 * (k + 1) + 1)| ≤ 2 := by
      have h1 : |(p' : ℝ) - ((p * x2 : Nat) : ℝ) / Q96R| ≤ 1 := by
        have h0 := abs_nat_shiftRight_sub_le (Nat.mul p x2) 96
        rw [show ((2 ^ 96 : Nat) : ℝ) = Q96R from rfl] at h0
        simpa only [show ((Nat.mul p x2 : Nat) : ℝ) = ((p * x2 : Nat) : ℝ) from rfl] using h0
      have hpLe : (p : ℝ) ≤ Q96R / 100 := by
        have hxpow : xR ^ (2 * k + 1) ≤ xR := by
          calc xR ^ (2 * k + 1) = xR ^ (2 * k) * xR := by rw [pow_succ]
            _ ≤ 1 * xR := mul_le_mul_of_nonneg_right (pow_le_one₀ hx0 (by linarith only [hxLe])) hx0
            _ = xR := one_mul _
        have hq2 : (2 : ℝ) ≤ Q96R / 1000 := by unfold Q96R; norm_num
        have hqSum : Q96R * (1 / 128 : ℝ) + Q96R / 1000 ≤ Q96R / 100 := by unfold Q96R; norm_num
        have hmul : Q96R * xR ^ (2 * k + 1) ≤ Q96R * (1 / 128 : ℝ) :=
          mul_le_mul_of_nonneg_left (hxpow.trans hxLe) Q96R_pos.le
        have hp2 : (p : ℝ) ≤ Q96R * xR ^ (2 * k + 1) + 2 := by
          have := (abs_le.mp hp).2; linarith only [this]
        exact hp2.trans ((add_le_add hmul hq2).trans hqSum)
      have h2 : |((p * x2 : Nat) : ℝ) / Q96R - Q96R * xR ^ (2 * (k + 1) + 1)| ≤ 1 := by
        have hsp : ((p * x2 : Nat) : ℝ) / Q96R - Q96R * xR ^ (2 * (k + 1) + 1) =
            (p : ℝ) * ((x2 : ℝ) / Q96R - xR ^ 2) + ((p : ℝ) - Q96R * xR ^ (2 * k + 1)) * xR ^ 2 := by
          push_cast; rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]; ring
        rw [hsp]
        have hA : |(p : ℝ) * ((x2 : ℝ) / Q96R - xR ^ 2)| ≤ 1 / 100 := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          calc _ ≤ (Q96R / 100) * (1 / Q96R) := mul_le_mul hpLe hx2Err (abs_nonneg _) (by positivity)
            _ = 1 / 100 := by field_simp [Q96R_pos.ne']
        have hB : |((p : ℝ) - Q96R * xR ^ (2 * k + 1)) * xR ^ 2| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg xR)]
          calc _ ≤ 2 * (1 / 128 : ℝ) ^ 2 := mul_le_mul hp (pow_le_pow_left₀ hx0 hxLe 2) (sq_nonneg _) (by norm_num)
            _ ≤ 1 / 2 := by norm_num
        linarith only [abs_add_le ((p : ℝ) * ((x2 : ℝ) / Q96R - xR ^ 2)) (((p : ℝ) - Q96R * xR ^ (2 * k + 1)) * xR ^ 2), hA, hB]
      exact (abs_sub_le (p' : ℝ) (((p * x2 : Nat) : ℝ) / Q96R) (Q96R * xR ^ (2 * (k + 1) + 1))).trans (by linarith only [h1, h2])
    have htermDiv : |(term : ℝ) / Q96R - xR ^ (2 * k + 1) / (2 * k + 1 : ℝ)| ≤ 3 / Q96R := by
      have hdPos : 0 < 2 * k + 1 := by omega
      have hdR : (1 : ℝ) ≤ ((2 * k + 1 : Nat) : ℝ) := by exact_mod_cast hdPos
      have htermEq : term = p / (2 * k + 1) := rfl
      have h1 : |(term : ℝ) - (p : ℝ) / ((2 * k + 1 : Nat) : ℝ)| ≤ 1 := by
        rw [htermEq]; exact abs_nat_div_sub_le p (2 * k + 1) hdPos
      have h2 : |(p : ℝ) / ((2 * k + 1 : Nat) : ℝ) - Q96R * xR ^ (2 * k + 1) / ((2 * k + 1 : Nat) : ℝ)| ≤ 2 := by
        rw [← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < ((2 * k + 1 : Nat) : ℝ) by linarith only [hdR])]
        exact (div_le_div_of_nonneg_right hp (by linarith only [hdR])).trans (div_le_self (by norm_num) hdR)
      have h3 : |(term : ℝ) - Q96R * xR ^ (2 * k + 1) / (2 * k + 1 : ℝ)| ≤ 3 := by
        have hcast : ((2 * k + 1 : Nat) : ℝ) = (2 * (k : ℝ) + 1) := by push_cast; rfl
        rw [hcast] at h1 h2
        linarith only [abs_sub_le (term : ℝ) ((p : ℝ) / (2 * (k : ℝ) + 1)) (Q96R * xR ^ (2 * k + 1) / (2 * (k : ℝ) + 1)), h1, h2]
      have heq : (term : ℝ) / Q96R - xR ^ (2 * k + 1) / (2 * k + 1 : ℝ) =
          ((term : ℝ) - Q96R * xR ^ (2 * k + 1) / (2 * k + 1 : ℝ)) / Q96R := by field_simp [Q96R_pos.ne']
      rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right h3 Q96R_pos.le
    have hland : Nat.land k 1 = k % 2 := by simpa using nat_land_mask k 1
    have hacc' : |((if Nat.beq (Nat.land k 1) 0 then Nat.add acc term else Nat.sub acc term : Nat) : ℝ) / Q96R -
        ∑ i ∈ range (k + 1), (-1 : ℝ) ^ i * xR ^ (2 * i + 1) / (2 * i + 1 : ℝ)| ≤
        (3 * (k + 1 : Nat) : ℝ) / Q96R := by
      rw [Finset.sum_range_succ]
      rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
      · have hb : Nat.beq (Nat.land k 1) 0 = true := by rw [hland, hk0]; decide
        simp only [hb, ite_true]
        have hcast : ((Nat.add acc term : Nat) : ℝ) / Q96R = (acc : ℝ) / Q96R + (term : ℝ) / Q96R := by
          change ((acc + term : Nat) : ℝ) / Q96R = _; push_cast; ring
        have hp1 : (-1 : ℝ) ^ k = 1 := by obtain ⟨q, rfl⟩ : ∃ q, k = 2 * q := ⟨k / 2, by omega⟩; rw [pow_mul]; norm_num
        rw [hcast, hp1, one_mul]
        have hsp : (acc : ℝ) / Q96R + (term : ℝ) / Q96R -
            ((∑ i ∈ range k, (-1 : ℝ) ^ i * xR ^ (2 * i + 1) / (2 * i + 1 : ℝ)) + xR ^ (2 * k + 1) / (2 * k + 1 : ℝ)) =
            ((acc : ℝ) / Q96R - ∑ i ∈ range k, (-1 : ℝ) ^ i * xR ^ (2 * i + 1) / (2 * i + 1 : ℝ)) +
            ((term : ℝ) / Q96R - xR ^ (2 * k + 1) / (2 * k + 1 : ℝ)) := by ring
        rw [hsp]
        have htri := (abs_add_le _ _).trans (add_le_add hacc htermDiv)
        push_cast; linarith
      · have hb : Nat.beq (Nat.land k 1) 0 = false := by rw [hland, hk1]; decide
        simp only [hb, Bool.false_eq_true, ite_false]
        have hle : term ≤ acc := hodd hk1
        have hcast : ((Nat.sub acc term : Nat) : ℝ) / Q96R = (acc : ℝ) / Q96R - (term : ℝ) / Q96R := by
          change ((acc - term : Nat) : ℝ) / Q96R = _; rw [Nat.cast_sub hle, sub_div]
        have hn1 : (-1 : ℝ) ^ k = -1 := by obtain ⟨q, rfl⟩ : ∃ q, k = 2 * q + 1 := ⟨k / 2, by omega⟩; rw [pow_succ, pow_mul]; norm_num
        rw [hcast, hn1]
        have hsp : (acc : ℝ) / Q96R - (term : ℝ) / Q96R -
            ((∑ i ∈ range k, (-1 : ℝ) ^ i * xR ^ (2 * i + 1) / (2 * i + 1 : ℝ)) + -1 * xR ^ (2 * k + 1) / (2 * k + 1 : ℝ)) =
            ((acc : ℝ) / Q96R - ∑ i ∈ range k, (-1 : ℝ) ^ i * xR ^ (2 * i + 1) / (2 * i + 1 : ℝ)) -
            ((term : ℝ) / Q96R - xR ^ (2 * k + 1) / (2 * k + 1 : ℝ)) := by ring
        rw [hsp]
        have htri := (abs_sub _ _).trans (add_le_add hacc htermDiv)
        push_cast; linarith
    have hodd' : (k + 1) % 2 = 1 → p' / (2 * (k + 1) + 1) ≤
        if Nat.beq (Nat.land k 1) 0 then Nat.add acc term else Nat.sub acc term := by
      intro hmod
      have hk0 : k % 2 = 0 := by omega
      have hb : Nat.beq (Nat.land k 1) 0 = true := by rw [hland, hk0]; decide
      simp only [hb, ite_true]
      have hp'Le : p' ≤ p := by
        dsimp only [p']; rw [nat_shiftRight_div]
        have : p * x2 ≤ p * 2 ^ 96 := Nat.mul_le_mul_left p hx2LeN
        exact (Nat.div_le_div_right this).trans_eq (Nat.mul_div_cancel p (Nat.pow_pos (by decide : 0 < 2)))
      have h2 : p' / (2 * (k + 1) + 1) ≤ p / (2 * k + 1) :=
        (Nat.div_le_div_right hp'Le).trans (Nat.div_le_div_left (by omega) (by omega))
      change p' / (2 * (k + 1) + 1) ≤ acc + p / (2 * k + 1); omega
    have hrec := ih (k + 1) p' (if Nat.beq (Nat.land k 1) 0 then Nat.add acc term else Nat.sub acc term) hodd' hp'Err hacc'
    simpa only [show k + 1 + rem = k + (rem + 1) by omega] using hrec

private theorem arctan_tail_step (xR c : ℝ) (n : Nat) (hxLe : |xR| ≤ c) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hnum : c ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (1 - c ^ 2)) ≤ 1 / Q96R) :
    |xR| ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (1 - |xR| ^ 2)) ≤ 1 / Q96R := by
  have h1m : 1 - c ^ 2 ≤ 1 - |xR| ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hxLe 2; linarith only [this]
  have hc2 : 0 < 1 - c ^ 2 := by nlinarith only [hc0, hc1]
  have hn : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  calc |xR| ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (1 - |xR| ^ 2))
      ≤ c ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (1 - c ^ 2)) :=
        div_le_div₀ (pow_nonneg hc0 _) (pow_le_pow_left₀ (abs_nonneg _) hxLe (2 * n + 1))
          (mul_pos hn hc2) (mul_le_mul_of_nonneg_left h1m hn.le)
    _ ≤ 1 / Q96R := hnum

theorem arctan96Once_spec {x96 : Nat} (hx : x96 ≤ 2 ^ 89) :
    |((arctan96Once x96 : ℝ) / Q96R) - Real.arctan ((x96 : ℝ) / Q96R)| ≤ 128 / Q96R := by
  set xR : ℝ := (x96 : ℝ) / Q96R
  have hx0 : 0 ≤ xR := by positivity
  have hx1 : |xR| < 1 := by
    rw [abs_of_nonneg hx0]
    calc (x96 : ℝ) / Q96R ≤ ((2 ^ 89 : Nat) : ℝ) / Q96R :=
          div_le_div_of_nonneg_right (by exact_mod_cast hx) Q96R_pos.le
      _ < 1 := by unfold Q96R; norm_num
  have hrun : ∀ (steps : Nat), steps ≤ 24 →
      (|xR| ^ (2 * steps + 1) / ((2 * (steps : ℝ) + 1) * (1 - |xR| ^ 2)) ≤ 1 / Q96R) →
      |((arctan96Aux (Nat.shiftRight (Nat.mul x96 x96) 96) steps 0 x96 0 : ℝ) / Q96R) - Real.arctan xR| ≤ 128 / Q96R := by
    intro steps hst htail
    have haux := arctan96Aux_spec hx steps 0 x96 0 (by omega)
      (by simp only [mul_zero, zero_add, pow_one, mul_div_cancel₀ _ Q96R_pos.ne', sub_self, abs_zero]; norm_num) (by simp)
    simp only [zero_add] at haux
    change |((arctan96Aux (Nat.shiftRight (Nat.mul x96 x96) 96) steps 0 x96 0 : ℝ) / Q96R) -
        ∑ i ∈ range steps, (-1 : ℝ) ^ i * xR ^ (2 * i + 1) / (2 * i + 1 : ℝ)| ≤ (3 * (steps : ℝ)) / Q96R at haux
    have ht := (arctan_taylor_bound hx1 steps).trans htail
    rw [abs_sub_comm] at ht
    have h72 : (3 * (steps : ℝ)) / Q96R + 1 / Q96R ≤ 128 / Q96R := by
      have : (steps : ℝ) ≤ 24 := by exact_mod_cast hst
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith only [this]) Q96R_pos.le
    linarith only [abs_sub_le ((arctan96Aux (Nat.shiftRight (Nat.mul x96 x96) 96) steps 0 x96 0 : ℝ) / Q96R)
      (∑ i ∈ range steps, (-1 : ℝ) ^ i * xR ^ (2 * i + 1) / (2 * i + 1 : ℝ)) (Real.arctan xR), haux, ht, h72]
  unfold arctan96Once
  set steps : Nat := if Nat.ble x96 (Nat.shiftLeft 1 84) then 5 else if Nat.ble x96 (Nat.shiftLeft 1 88) then 10 else 24
  refine hrun steps (by dsimp only [steps]; split_ifs <;> decide) ?_
  by_cases h84 : Nat.ble x96 (Nat.shiftLeft 1 84) = true
  · have hs : steps = 5 := by dsimp only [steps]; simp only [h84, ite_true]
    rw [hs]
    refine arctan_tail_step xR (1 / 2 ^ 12) 5 ?_ (by norm_num) (by norm_num) (by unfold Q96R; norm_num)
    have h84' : x96 ≤ 2 ^ 84 := by simpa [nat_shiftLeft_mul] using Nat.le_of_ble_eq_true h84
    rw [abs_of_nonneg hx0]
    calc (x96 : ℝ) / Q96R ≤ ((2 ^ 84 : Nat) : ℝ) / Q96R :=
          div_le_div_of_nonneg_right (by exact_mod_cast h84') Q96R_pos.le
      _ = 1 / 2 ^ 12 := by unfold Q96R; norm_num
  · by_cases h88 : Nat.ble x96 (Nat.shiftLeft 1 88) = true
    · have hs : steps = 10 := by dsimp only [steps]; simp only [h84, h88, Bool.false_eq_true, ite_false, ite_true]
      rw [hs]
      refine arctan_tail_step xR (1 / 2 ^ 8) 10 ?_ (by norm_num) (by norm_num) (by unfold Q96R; norm_num)
      have h88' : x96 ≤ 2 ^ 88 := by simpa [nat_shiftLeft_mul] using Nat.le_of_ble_eq_true h88
      rw [abs_of_nonneg hx0]
      calc (x96 : ℝ) / Q96R ≤ ((2 ^ 88 : Nat) : ℝ) / Q96R :=
            div_le_div_of_nonneg_right (by exact_mod_cast h88') Q96R_pos.le
        _ = 1 / 2 ^ 8 := by unfold Q96R; norm_num
    · have hs : steps = 24 := by dsimp only [steps]; simp only [h84, h88, Bool.false_eq_true, ite_false]
      rw [hs]
      refine arctan_tail_step xR (1 / 2 ^ 7) 24 ?_ (by norm_num) (by norm_num) (by unfold Q96R; norm_num)
      rw [abs_of_nonneg hx0]
      calc (x96 : ℝ) / Q96R ≤ ((2 ^ 89 : Nat) : ℝ) / Q96R :=
            div_le_div_of_nonneg_right (by exact_mod_cast hx) Q96R_pos.le
        _ = 1 / 2 ^ 7 := by unfold Q96R; norm_num

private theorem correctionN48_combine_spec {p : ℝ} {csDen csNum : CN48} {out : Nat}
    (hdenErr : |n48Val csDen.re - Real.cos (2 * Real.pi * p)| ≤ 232 / Q48R)
    (hnumErr : |n48Val csNum.re - Real.cos (2 * Real.pi * (p ^ 2 - p - 1 / 16))| ≤ 252 / Q48R)
    (h : (let denNeg := Nat.blt csDen.re B48
          let denAbs := if denNeg then Nat.sub B48 csDen.re else Nat.sub csDen.re B48
          let numNeg := Nat.blt csNum.re B48
          let numAbs := if numNeg then Nat.sub B48 csNum.re else Nat.sub csNum.re B48
          if Nat.blt (Nat.shiftLeft 1 40) denAbs then
            let qMag := Nat.div (Nat.shiftLeft numAbs 48) denAbs
            some (if numNeg == denNeg then Nat.add B48 qMag else Nat.sub B48 qMag)
          else none) = some out) :
    |n48Val out - correction p| ≤ ((2 ^ 28 : Nat) : ℝ) / Q48R := by
  set denNeg := Nat.blt csDen.re B48
  set denAbs := if denNeg then Nat.sub B48 csDen.re else Nat.sub csDen.re B48
  set numNeg := Nat.blt csNum.re B48
  set numAbs := if numNeg then Nat.sub B48 csNum.re else Nat.sub csNum.re B48
  by_cases hden : Nat.blt (Nat.shiftLeft 1 40) denAbs = true
  · have hout : (let qMag := Nat.div (Nat.shiftLeft numAbs 48) denAbs
        if numNeg == denNeg then Nat.add B48 qMag else Nat.sub B48 qMag) = out := by
      change (if Nat.blt (Nat.shiftLeft 1 40) denAbs then _ else none) = some out at h
      rw [if_pos hden] at h; exact Option.some.inj h
    have hdenAbsGt : 2 ^ 40 < denAbs := by simpa [nat_shiftLeft_mul] using Nat.blt_eq.mp hden
    have hdenVal : |n48Val csDen.re| = (denAbs : ℝ) / Q48R := by
      unfold n48Val; dsimp only [denAbs, denNeg]
      by_cases hlt : csDen.re < B48
      · simp only [Nat.blt_eq.mpr hlt, ite_true]
        rw [show Nat.sub B48 csDen.re = B48 - csDen.re from rfl, Nat.cast_sub hlt.le,
          abs_div, abs_of_pos Q48R_pos, abs_of_neg (by unfold B48R; linarith [show (csDen.re : ℝ) < B48 by exact_mod_cast hlt])]
        unfold B48R; ring
      · have hge : B48 ≤ csDen.re := Nat.le_of_not_lt hlt
        have hb : Nat.blt csDen.re B48 = false := Bool.eq_false_iff.mpr fun hc => hlt (Nat.blt_eq.mp hc)
        simp only [hb, Bool.false_eq_true, ite_false]
        rw [show Nat.sub csDen.re B48 = csDen.re - B48 from rfl, Nat.cast_sub hge,
          abs_div, abs_of_pos Q48R_pos, abs_of_nonneg (by unfold B48R; linarith [show (B48 : ℝ) ≤ csDen.re by exact_mod_cast hge])]
    have hnumVal : |n48Val csNum.re| = (numAbs : ℝ) / Q48R := by
      unfold n48Val; dsimp only [numAbs, numNeg]
      by_cases hlt : csNum.re < B48
      · simp only [Nat.blt_eq.mpr hlt, ite_true]
        rw [show Nat.sub B48 csNum.re = B48 - csNum.re from rfl, Nat.cast_sub hlt.le,
          abs_div, abs_of_pos Q48R_pos, abs_of_neg (by unfold B48R; linarith [show (csNum.re : ℝ) < B48 by exact_mod_cast hlt])]
        unfold B48R; ring
      · have hge : B48 ≤ csNum.re := Nat.le_of_not_lt hlt
        have hb : Nat.blt csNum.re B48 = false := Bool.eq_false_iff.mpr fun hc => hlt (Nat.blt_eq.mp hc)
        simp only [hb, Bool.false_eq_true, ite_false]
        rw [show Nat.sub csNum.re B48 = csNum.re - B48 from rfl, Nat.cast_sub hge,
          abs_div, abs_of_pos Q48R_pos, abs_of_nonneg (by unfold B48R; linarith [show (B48 : ℝ) ≤ csNum.re by exact_mod_cast hge])]
    have hdenLo : (1 : ℝ) / 256 < |n48Val csDen.re| := by
      rw [hdenVal]
      calc (1 : ℝ) / 256 = ((2 ^ 40 : Nat) : ℝ) / Q48R := by unfold Q48R Q48; norm_num
        _ < (denAbs : ℝ) / Q48R := div_lt_div_of_pos_right (by exact_mod_cast hdenAbsGt) Q48R_pos
    have hcosLo : (1 : ℝ) / 512 < |Real.cos (2 * Real.pi * p)| := by
      have hq : (232 : ℝ) / Q48R < 1 / 512 := by unfold Q48R Q48; norm_num
      linarith only [abs_sub_abs_le_abs_sub (n48Val csDen.re) (Real.cos (2 * Real.pi * p)), hdenErr, hdenLo, hq]
    have hcosNe : Real.cos (2 * Real.pi * p) ≠ 0 := fun hz => by rw [hz, abs_zero] at hcosLo; norm_num at hcosLo
    have hdenNe : n48Val csDen.re ≠ 0 := fun hz => by rw [hz, abs_zero] at hdenLo; norm_num at hdenLo
    have hcorrEq : correction p = Real.cos (2 * Real.pi * (p ^ 2 - p - 1 / 16)) / Real.cos (2 * Real.pi * p) := by
      have hc := cos_mul_correction p; rw [← hc]; field_simp [hcosNe]
    have hquotErr : |n48Val csNum.re / n48Val csDen.re - correction p| ≤ ((2 ^ 27 : Nat) : ℝ) / Q48R := by
      rw [hcorrEq, div_sub_div _ _ hdenNe hcosNe, abs_div, abs_mul]
      have hnumTop : |n48Val csNum.re * Real.cos (2 * Real.pi * p) -
          n48Val csDen.re * Real.cos (2 * Real.pi * (p ^ 2 - p - 1 / 16))| ≤ 500 / Q48R := by
        have hsp : n48Val csNum.re * Real.cos (2 * Real.pi * p) -
            n48Val csDen.re * Real.cos (2 * Real.pi * (p ^ 2 - p - 1 / 16)) =
            (n48Val csNum.re - Real.cos (2 * Real.pi * (p ^ 2 - p - 1 / 16))) * Real.cos (2 * Real.pi * p) -
            (n48Val csDen.re - Real.cos (2 * Real.pi * p)) * Real.cos (2 * Real.pi * (p ^ 2 - p - 1 / 16)) := by ring
        rw [hsp]
        have h1 : |(n48Val csNum.re - Real.cos (2 * Real.pi * (p ^ 2 - p - 1 / 16))) * Real.cos (2 * Real.pi * p)| ≤ 252 / Q48R := by
          rw [abs_mul]
          calc _ ≤ (252 / Q48R) * 1 := mul_le_mul hnumErr (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
            _ = 252 / Q48R := mul_one _
        have h2 : |(n48Val csDen.re - Real.cos (2 * Real.pi * p)) * Real.cos (2 * Real.pi * (p ^ 2 - p - 1 / 16))| ≤ 232 / Q48R := by
          rw [abs_mul]
          calc _ ≤ (232 / Q48R) * 1 := mul_le_mul hdenErr (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
            _ = 232 / Q48R := mul_one _
        linarith only [abs_sub ((n48Val csNum.re - Real.cos (2 * Real.pi * (p ^ 2 - p - 1 / 16))) * Real.cos (2 * Real.pi * p))
          ((n48Val csDen.re - Real.cos (2 * Real.pi * p)) * Real.cos (2 * Real.pi * (p ^ 2 - p - 1 / 16))), h1, h2, Q48R_pos]
      have hprodLo : (1 : ℝ) / (256 * 512) < |n48Val csDen.re| * |Real.cos (2 * Real.pi * p)| := by
        have := mul_lt_mul'' hdenLo hcosLo (by norm_num) (by norm_num)
        linarith only [this]
      calc _ ≤ (500 / Q48R) / ((1 : ℝ) / (256 * 512)) := div_le_div₀ (by positivity) hnumTop (by norm_num) hprodLo.le
        _ = (500 * 256 * 512 : ℝ) / Q48R := by ring
        _ ≤ ((2 ^ 27 : Nat) : ℝ) / Q48R := div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
    set qMag := Nat.div (Nat.shiftLeft numAbs 48) denAbs
    have hnumAbsLe : numAbs ≤ 2 * Q48 := by
      have h1 : |n48Val csNum.re| ≤ 2 := by
        have hq : (252 : ℝ) / Q48R ≤ 1 := by unfold Q48R Q48; norm_num
        linarith only [abs_sub_abs_le_abs_sub (n48Val csNum.re) (Real.cos (2 * Real.pi * (p ^ 2 - p - 1 / 16))),
          Real.abs_cos_le_one (2 * Real.pi * (p ^ 2 - p - 1 / 16)), hnumErr, hq]
      rw [hnumVal, div_le_iff₀ Q48R_pos] at h1
      exact_mod_cast h1
    have hqMagLeB : qMag ≤ B48 := by
      dsimp only [qMag]; rw [nat_shiftLeft_mul]
      have h1 : numAbs * 2 ^ 48 / denAbs ≤ (2 * Q48 * 2 ^ 48) / 2 ^ 40 :=
        (Nat.div_le_div_right (Nat.mul_le_mul_right _ hnumAbsLe)).trans
          (Nat.div_le_div_left hdenAbsGt.le (Nat.pow_pos (by decide : 0 < 2)))
      exact h1.trans (by unfold Q48 B48; decide)
    have hdenPos : 0 < denAbs := Nat.lt_trans (Nat.pow_pos (by decide : 0 < 2)) hdenAbsGt
    have hqRound : abs ((qMag : ℝ) / Q48R - |n48Val csNum.re| / |n48Val csDen.re|) ≤ 1 / Q48R := by
      have h1 := abs_nat_div_sub_le (Nat.shiftLeft numAbs 48) denAbs hdenPos
      have h48 : ((2 ^ 48 : Nat) : ℝ) = Q48R := by unfold Q48R Q48; norm_num
      have heq : (qMag : ℝ) / Q48R - |n48Val csNum.re| / |n48Val csDen.re| =
          ((qMag : ℝ) - ((Nat.shiftLeft numAbs 48 : Nat) : ℝ) / (denAbs : ℝ)) / Q48R := by
        rw [hnumVal, hdenVal, nat_shiftLeft_mul, Nat.cast_mul, h48]
        field_simp [Q48R_pos.ne', (show (denAbs : ℝ) ≠ 0 by exact_mod_cast Nat.ne_of_gt hdenPos)]
      rw [heq, abs_div, abs_of_pos Q48R_pos]; exact div_le_div_of_nonneg_right h1 Q48R_pos.le
    have houtRound : |n48Val out - n48Val csNum.re / n48Val csDen.re| ≤ 1 / Q48R := by
      rw [← hout]
      have hdenSign : n48Val csDen.re = if denNeg then -|n48Val csDen.re| else |n48Val csDen.re| := by
        dsimp only [denNeg]; by_cases hlt : csDen.re < B48
        · simp only [Nat.blt_eq.mpr hlt, ite_true]
          have hneg : n48Val csDen.re < 0 := by
            unfold n48Val B48R; exact div_neg_of_neg_of_pos (by linarith [show (csDen.re : ℝ) < B48 by exact_mod_cast hlt]) Q48R_pos
          rw [abs_of_neg hneg, neg_neg]
        · have hb : Nat.blt csDen.re B48 = false := Bool.eq_false_iff.mpr fun hc => hlt (Nat.blt_eq.mp hc)
          simp only [hb, Bool.false_eq_true, ite_false]
          have hnn : 0 ≤ n48Val csDen.re := by
            unfold n48Val B48R; exact div_nonneg (by linarith [show (B48 : ℝ) ≤ csDen.re by exact_mod_cast Nat.le_of_not_lt hlt]) Q48R_pos.le
          rw [abs_of_nonneg hnn]
      have hnumSign : n48Val csNum.re = if numNeg then -|n48Val csNum.re| else |n48Val csNum.re| := by
        dsimp only [numNeg]; by_cases hlt : csNum.re < B48
        · simp only [Nat.blt_eq.mpr hlt, ite_true]
          have hneg : n48Val csNum.re < 0 := by
            unfold n48Val B48R; exact div_neg_of_neg_of_pos (by linarith [show (csNum.re : ℝ) < B48 by exact_mod_cast hlt]) Q48R_pos
          rw [abs_of_neg hneg, neg_neg]
        · have hb : Nat.blt csNum.re B48 = false := Bool.eq_false_iff.mpr fun hc => hlt (Nat.blt_eq.mp hc)
          simp only [hb, Bool.false_eq_true, ite_false]
          have hnn : 0 ≤ n48Val csNum.re := by
            unfold n48Val B48R; exact div_nonneg (by linarith [show (B48 : ℝ) ≤ csNum.re by exact_mod_cast Nat.le_of_not_lt hlt]) Q48R_pos.le
          rw [abs_of_nonneg hnn]
      have haddVal : n48Val (Nat.add B48 qMag) = (qMag : ℝ) / Q48R := by
        unfold n48Val B48R; change (((B48 + qMag : Nat) : ℝ) - (B48 : ℝ)) / Q48R = _; push_cast; ring
      have hsubVal : n48Val (Nat.sub B48 qMag) = -((qMag : ℝ) / Q48R) := by
        unfold n48Val B48R; change (((B48 - qMag : Nat) : ℝ) - (B48 : ℝ)) / Q48R = _; rw [Nat.cast_sub hqMagLeB]; ring
      rw [hnumSign, hdenSign]
      by_cases hnn : numNeg = true <;> by_cases hdn : denNeg = true
      · have heqB : (numNeg == denNeg) = true := by simp [hnn, hdn]
        rw [heqB]
        simp only [hnn, hdn, ite_true, neg_div_neg_eq, haddVal]; exact hqRound
      · have hdnF : denNeg = false := Bool.eq_false_iff.mpr hdn
        have heqB : (numNeg == denNeg) = false := by simp [hnn, hdnF]
        rw [heqB]
        simp only [hnn, hdnF, Bool.false_eq_true, ite_true, ite_false, neg_div, hsubVal]
        rw [show -((qMag : ℝ) / Q48R) - -(|n48Val csNum.re| / |n48Val csDen.re|) =
          -((qMag : ℝ) / Q48R - |n48Val csNum.re| / |n48Val csDen.re|) by ring, abs_neg]; exact hqRound
      · have hnnF : numNeg = false := Bool.eq_false_iff.mpr hnn
        have heqB : (numNeg == denNeg) = false := by simp [hnnF, hdn]
        rw [heqB]
        simp only [hnnF, hdn, Bool.false_eq_true, ite_true, ite_false, div_neg, hsubVal]
        rw [show -((qMag : ℝ) / Q48R) - -(|n48Val csNum.re| / |n48Val csDen.re|) =
          -((qMag : ℝ) / Q48R - |n48Val csNum.re| / |n48Val csDen.re|) by ring, abs_neg]; exact hqRound
      · have hnnF : numNeg = false := Bool.eq_false_iff.mpr hnn
        have hdnF : denNeg = false := Bool.eq_false_iff.mpr hdn
        have heqB : (numNeg == denNeg) = true := by simp [hnnF, hdnF]
        rw [heqB]
        simp only [hnnF, hdnF, Bool.false_eq_true, ite_true, ite_false, haddVal]; exact hqRound
    have hsum : (1 : ℝ) / Q48R + ((2 ^ 27 : Nat) : ℝ) / Q48R ≤ ((2 ^ 28 : Nat) : ℝ) / Q48R := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) Q48R_pos.le
    linarith only [abs_sub_le (n48Val out) (n48Val csNum.re / n48Val csDen.re) (correction p), houtRound, hquotErr, hsum]
  · change (if Nat.blt (Nat.shiftLeft 1 40) denAbs then _ else none) = some out at h
    rw [if_neg hden] at h; cases h

theorem correctionN48_spec {p96 : Nat} {p : ℝ} {out : Nat}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hpErr : |(p96 : ℝ) / Q96R - p| ≤ 1 / Q48R)
    (h : correctionN48 p96 = some out) :
    |n48Val out - correction p| ≤ ((2 ^ 28 : Nat) : ℝ) / Q48R := by
  unfold correctionN48 at h
  by_cases hgt : Nat.blt (Nat.shiftLeft 1 96) p96 = true
  · rw [if_pos hgt] at h; cases h
  · rw [if_neg hgt] at h
    have hp96Le : p96 ≤ 2 ^ 96 :=
      Nat.le_of_not_lt fun hc => hgt (by simpa [nat_shiftLeft_mul] using Nat.blt_eq.mpr hc)
    set pR : ℝ := (p96 : ℝ) / Q96R
    have hpR0 : 0 ≤ pR := by positivity
    have hpR1 : pR ≤ 1 := by
      dsimp only [pR]; rw [div_le_one Q96R_pos]; exact_mod_cast hp96Le
    have h2piLe : twoPi96N ≤ 2 ^ 99 := by unfold twoPi96N; decide
    set denArg := Nat.shiftRight (Nat.mul twoPi96N p96) 96
    have hdenArg140 : denArg ≤ 2 ^ 140 := by
      dsimp only [denArg]; rw [nat_shiftRight_div]
      exact (Nat.div_le_div_right (Nat.mul_le_mul h2piLe hp96Le)).trans (by norm_num)
    have hdenArgErr : |(denArg : ℝ) / Q96R - 2 * Real.pi * p| ≤ 8 / Q48R := by
      have h1 := abs_nat_shiftRight_sub_le (twoPi96N * p96) 96
      have hq : ((2 ^ 96 : Nat) : ℝ) = Q96R := rfl; rw [hq] at h1
      have hsh : |(denArg : ℝ) / Q96R - ((twoPi96N : ℝ) / Q96R) * pR| ≤ 1 / Q96R := by
        have heq : (denArg : ℝ) / Q96R - ((twoPi96N : ℝ) / Q96R) * pR =
            ((denArg : ℝ) - ((twoPi96N * p96 : Nat) : ℝ) / Q96R) / Q96R := by
          dsimp only [pR]; push_cast; field_simp [Q96R_pos.ne']
        rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right h1 Q96R_pos.le
      have hmul : |((twoPi96N : ℝ) / Q96R) * pR - 2 * Real.pi * p| ≤ 7 / Q48R := by
        have hsp : ((twoPi96N : ℝ) / Q96R) * pR - 2 * Real.pi * p =
            ((twoPi96N : ℝ) / Q96R - 2 * Real.pi) * pR + (2 * Real.pi) * (pR - p) := by ring
        rw [hsp]
        have hA : |((twoPi96N : ℝ) / Q96R - 2 * Real.pi) * pR| ≤ 1 / Q96R := by
          rw [abs_mul, abs_of_nonneg hpR0]
          calc _ ≤ (1 / Q96R) * 1 := mul_le_mul verifiedQ96Consts.twoPi hpR1 hpR0 (by positivity)
            _ = 1 / Q96R := mul_one _
        have hB : |(2 * Real.pi) * (pR - p)| ≤ 6.5 / Q48R := by
          rw [abs_mul, abs_of_pos (by positivity)]
          calc _ ≤ 6.5 * (1 / Q48R) := mul_le_mul (by linarith [Real.pi_lt_d2]) hpErr (abs_nonneg _) (by norm_num)
            _ = 6.5 / Q48R := by ring
        have hq48 : (1 : ℝ) / Q96R ≤ 0.5 / Q48R := by unfold Q96R Q48R Q48; norm_num
        linarith only [abs_add_le (((twoPi96N : ℝ) / Q96R - 2 * Real.pi) * pR) ((2 * Real.pi) * (pR - p)), hA, hB, hq48]
      have hq48 : (1 : ℝ) / Q96R ≤ 1 / Q48R := by unfold Q96R Q48R Q48; norm_num
      linarith only [abs_sub_le ((denArg : ℝ) / Q96R) (((twoPi96N : ℝ) / Q96R) * pR) (2 * Real.pi * p), hsh, hmul, hq48]
    have hdenErr : |n48Val (cosSinPos48 denArg).re - Real.cos (2 * Real.pi * p)| ≤ 232 / Q48R := by
      have h1 := (cosSinPos48_spec hdenArg140).1
      have h2 := (Real.abs_cos_sub_cos_le ((denArg : ℝ) / Q96R) (2 * Real.pi * p)).trans hdenArgErr
      linarith only [abs_sub_le (n48Val (cosSinPos48 denArg).re) (Real.cos ((denArg : ℝ) / Q96R)) (Real.cos (2 * Real.pi * p)), h1, h2]
    set p2 := Nat.shiftRight (Nat.mul p96 p96) 96
    set qNegMag := Nat.sub (Nat.add p96 (Nat.shiftLeft 1 92)) p2
    have hp2Le : p2 ≤ p96 := by
      dsimp only [p2]; rw [nat_shiftRight_div]
      have : p96 * p96 ≤ p96 * 2 ^ 96 := Nat.mul_le_mul_left p96 hp96Le
      exact (Nat.div_le_div_right this).trans_eq (Nat.mul_div_cancel p96 (Nat.pow_pos (by decide : 0 < 2)))
    have hqNegLe : qNegMag ≤ 2 ^ 97 := by
      have h1 : qNegMag ≤ p96 + Nat.shiftLeft 1 92 := Nat.sub_le _ _
      rw [nat_shiftLeft_mul] at h1
      exact h1.trans ((Nat.add_le_add_right hp96Le _).trans (by decide))
    have hqNegErr : |(qNegMag : ℝ) / Q96R - (p + 1 / 16 - p ^ 2)| ≤ 4 / Q48R := by
      have hcast : (qNegMag : ℝ) / Q96R = pR + 1 / 16 - (p2 : ℝ) / Q96R := by
        dsimp only [qNegMag, pR]
        have hle : p2 ≤ p96 + Nat.shiftLeft 1 92 := hp2Le.trans (Nat.le_add_right _ _)
        change ((p96 + Nat.shiftLeft 1 92 - p2 : Nat) : ℝ) / Q96R = _
        rw [Nat.cast_sub hle, Nat.cast_add]
        have h92 : ((Nat.shiftLeft 1 92 : Nat) : ℝ) / Q96R = 1 / 16 := by rw [nat_shiftLeft_mul]; unfold Q96R; norm_num
        rw [sub_div, add_div, h92]
      have hp2Err : |(p2 : ℝ) / Q96R - p ^ 2| ≤ 2.5 / Q48R := by
        have h1 := abs_nat_shiftRight_sub_le (p96 * p96) 96
        have hq : ((2 ^ 96 : Nat) : ℝ) = Q96R := rfl; rw [hq] at h1
        have hsh : |(p2 : ℝ) / Q96R - pR ^ 2| ≤ 1 / Q96R := by
          have heq : (p2 : ℝ) / Q96R - pR ^ 2 = ((p2 : ℝ) - ((p96 * p96 : Nat) : ℝ) / Q96R) / Q96R := by
            dsimp only [pR]; push_cast; field_simp [Q96R_pos.ne']
          rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right h1 Q96R_pos.le
        have hsq : |pR ^ 2 - p ^ 2| ≤ 2 / Q48R := by
          rw [show pR ^ 2 - p ^ 2 = (pR - p) * (pR + p) by ring, abs_mul, abs_of_nonneg (show 0 ≤ pR + p by linarith only [hpR0, hp0])]
          calc |pR - p| * (pR + p) ≤ (1 / Q48R) * 2 := mul_le_mul hpErr (by linarith only [hpR1, hp1]) (by linarith only [hpR0, hp0]) (by positivity)
            _ = 2 / Q48R := by ring
        have hq48 : (1 : ℝ) / Q96R ≤ 0.5 / Q48R := by unfold Q96R Q48R Q48; norm_num
        linarith only [abs_sub_le ((p2 : ℝ) / Q96R) (pR ^ 2) (p ^ 2), hsh, hsq, hq48]
      rw [hcast]
      have hsp : (pR + 1 / 16 - (p2 : ℝ) / Q96R) - (p + 1 / 16 - p ^ 2) = (pR - p) - ((p2 : ℝ) / Q96R - p ^ 2) := by ring
      rw [hsp]; linarith only [abs_sub (pR - p) ((p2 : ℝ) / Q96R - p ^ 2), hpErr, hp2Err, Q48R_pos]
    set numArg := Nat.shiftRight (Nat.mul twoPi96N qNegMag) 96
    have hnumArg140 : numArg ≤ 2 ^ 140 := by
      dsimp only [numArg]; rw [nat_shiftRight_div]
      exact (Nat.div_le_div_right (Nat.mul_le_mul h2piLe hqNegLe)).trans (by norm_num)
    have hnumArgErr : |(numArg : ℝ) / Q96R - 2 * Real.pi * (p + 1 / 16 - p ^ 2)| ≤ 28 / Q48R := by
      have h1 := abs_nat_shiftRight_sub_le (twoPi96N * qNegMag) 96
      have hq : ((2 ^ 96 : Nat) : ℝ) = Q96R := rfl; rw [hq] at h1
      have hsh : |(numArg : ℝ) / Q96R - ((twoPi96N : ℝ) / Q96R) * ((qNegMag : ℝ) / Q96R)| ≤ 1 / Q96R := by
        have heq : (numArg : ℝ) / Q96R - ((twoPi96N : ℝ) / Q96R) * ((qNegMag : ℝ) / Q96R) =
            ((numArg : ℝ) - ((twoPi96N * qNegMag : Nat) : ℝ) / Q96R) / Q96R := by
          push_cast; field_simp [Q96R_pos.ne']
        rw [heq, abs_div, abs_of_pos Q96R_pos]; exact div_le_div_of_nonneg_right h1 Q96R_pos.le
      have hqLe2 : (qNegMag : ℝ) / Q96R ≤ 2 := by
        calc (qNegMag : ℝ) / Q96R ≤ ((2 ^ 97 : Nat) : ℝ) / Q96R :=
              div_le_div_of_nonneg_right (by exact_mod_cast hqNegLe) Q96R_pos.le
          _ = 2 := by unfold Q96R; norm_num
      have hmul : |((twoPi96N : ℝ) / Q96R) * ((qNegMag : ℝ) / Q96R) - 2 * Real.pi * (p + 1 / 16 - p ^ 2)| ≤ 27 / Q48R := by
        have hsp : ((twoPi96N : ℝ) / Q96R) * ((qNegMag : ℝ) / Q96R) - 2 * Real.pi * (p + 1 / 16 - p ^ 2) =
            ((twoPi96N : ℝ) / Q96R - 2 * Real.pi) * ((qNegMag : ℝ) / Q96R) +
            (2 * Real.pi) * ((qNegMag : ℝ) / Q96R - (p + 1 / 16 - p ^ 2)) := by ring
        rw [hsp]
        have hA : |((twoPi96N : ℝ) / Q96R - 2 * Real.pi) * ((qNegMag : ℝ) / Q96R)| ≤ 2 / Q96R := by
          rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Q96R_pos.le)]
          calc _ ≤ (1 / Q96R) * 2 := mul_le_mul verifiedQ96Consts.twoPi hqLe2 (by positivity) (by positivity)
            _ = 2 / Q96R := by ring
        have hB : |(2 * Real.pi) * ((qNegMag : ℝ) / Q96R - (p + 1 / 16 - p ^ 2))| ≤ 26 / Q48R := by
          rw [abs_mul, abs_of_pos (by positivity)]
          calc _ ≤ 6.5 * (4 / Q48R) := mul_le_mul (by linarith [Real.pi_lt_d2]) hqNegErr (abs_nonneg _) (by norm_num)
            _ = 26 / Q48R := by ring
        have hq48 : (2 : ℝ) / Q96R ≤ 1 / Q48R := by unfold Q96R Q48R Q48; norm_num
        linarith only [abs_add_le (((twoPi96N : ℝ) / Q96R - 2 * Real.pi) * ((qNegMag : ℝ) / Q96R))
          ((2 * Real.pi) * ((qNegMag : ℝ) / Q96R - (p + 1 / 16 - p ^ 2))), hA, hB, hq48]
      have hq48 : (1 : ℝ) / Q96R ≤ 1 / Q48R := by unfold Q96R Q48R Q48; norm_num
      linarith only [abs_sub_le ((numArg : ℝ) / Q96R) (((twoPi96N : ℝ) / Q96R) * ((qNegMag : ℝ) / Q96R)) (2 * Real.pi * (p + 1 / 16 - p ^ 2)), hsh, hmul, hq48]
    have hnumErr : |n48Val (cosSinPos48 numArg).re - Real.cos (2 * Real.pi * (p ^ 2 - p - 1 / 16))| ≤ 252 / Q48R := by
      have h1 := (cosSinPos48_spec hnumArg140).1
      have hcosNeg : Real.cos (2 * Real.pi * (p + 1 / 16 - p ^ 2)) = Real.cos (2 * Real.pi * (p ^ 2 - p - 1 / 16)) := by
        rw [show 2 * Real.pi * (p + 1 / 16 - p ^ 2) = -(2 * Real.pi * (p ^ 2 - p - 1 / 16)) by ring, Real.cos_neg]
      have h2 := (Real.abs_cos_sub_cos_le ((numArg : ℝ) / Q96R) (2 * Real.pi * (p + 1 / 16 - p ^ 2))).trans hnumArgErr
      rw [hcosNeg] at h2
      linarith only [abs_sub_le (n48Val (cosSinPos48 numArg).re) (Real.cos ((numArg : ℝ) / Q96R)) (Real.cos (2 * Real.pi * (p ^ 2 - p - 1 / 16))), h1, h2]
    exact correctionN48_combine_spec hdenErr hnumErr h

end Buthe.StageTwo.Opt.OSBridge
