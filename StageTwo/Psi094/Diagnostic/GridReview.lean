import Opt.Stage3GVPointwiseEndToEnd

/-!
A diagnostic for the single-grid, full-list use of the screened-leaves theorem.
This is a necessary-condition test. It does not disprove the Chebyshev bound.
-/

namespace GridReview

open Complex Buthe Buthe.Opt.Stage3BandlimitedFormula Buthe.Opt.Stage3BandlimitedMain
open Buthe.Opt.Stage3EndToEndKernel Buthe.Opt.Stage3GVPointwiseKernel
open Buthe.Opt.Stage3GVPointwiseEndToEnd

noncomputable section

/-- The part of the list in the test band, counted with multiplicity. -/
def bandWeight (H : ℝ) (b : ZeroBox) : ℝ :=
  if 9000000000 ≤ boxClampedMid H b ∧ boxClampedMid H b ≤ 16000000000
  then (b.multiplicity : ℝ) else 0

/-- The two summands in hD2 or hD8 at σ = 2, before the factor 2. -/
def moment (K : ℝ → ℝ → ℂ → ℂ) (H : ℝ) (p : ℕ) (b : ZeroBox) : ℝ :=
  (b.multiplicity : ℝ) * |boxClampedMid H b| ^ p *
      ‖K 2 H ((1 / 2 : ℂ) + (boxClampedMid H b : ℂ) * I)‖

lemma kernel_gap {H y : ℝ} (hlo : 20000000000 ≤ H) (hhi : H ≤ 40000000000)
    (hy : y ≤ 16000000000) :
    (3 : ℝ) / 100000000000 ≤
      ‖gvKM_pos 2 H ((1 / 2 : ℂ) + (y : ℂ) * I)‖ +
      ‖gvKm_pos 2 H ((1 / 2 : ℂ) + (y : ℂ) * I)‖ := by
  let s : ℂ := 1 / 2 + (y : ℂ) * I
  have hp : 0 < H := by linarith
  have hk : gvKM_pos 2 H s - gvKm_pos 2 H s =
      ((2 * Real.pi / H : ℝ) : ℂ) + ((2 * Real.pi / H ^ 2 : ℝ) : ℂ) * I * (s - 2) := by
    unfold gvKM_pos gvKm_pos gvAm gvBm
    push_cast
    ring
  have hr : (gvKM_pos 2 H s - gvKm_pos 2 H s).re =
      2 * Real.pi * (H - y) / H ^ 2 := by
    have hs : ∀ a b : ℝ, ((a : ℂ) + (b : ℂ) * I * (s - 2)).re = a - b * y := by
      intro a b
      simp [s]
      ring
    rw [hk, hs]
    field_simp
  have hgap : 3 / 100000000000 ≤ 2 * Real.pi * (H - y) / H ^ 2 := by
    rw [le_div_iff₀ (by positivity : 0 < H ^ 2)]
    have hpy := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (show 0 ≤ H - y by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hhi hp.le]
  rw [← hr] at hgap
  exact hgap.trans ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_sub_le _ _)))

lemma moment_lower {H : ℝ} (hlo : 20000000000 ≤ H) (hhi : H ≤ 40000000000)
    (p : ℕ) (bs : List ZeroBox) :
    (bs.map (bandWeight H)).sum * ((9000000000 : ℝ)^p * (3 / 100000000000)) ≤
    (bs.map (moment gvKM_pos H p)).sum + (bs.map (moment gvKm_pos H p)).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have ht : bandWeight H b * ((9000000000 : ℝ)^p * (3 / 100000000000)) ≤
        moment gvKM_pos H p b + moment gvKm_pos H p b := by
      unfold bandWeight moment
      split
      · rename_i hy
        rw [← mul_add, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul
          (pow_le_pow_left₀ (by norm_num) (hy.1.trans (le_abs_self _)) p)
          (kernel_gap hlo hhi hy.2) (by norm_num) (by positivity)) (by positivity)
      · rw [zero_mul]
        positivity
    simp only [List.map_cons, List.sum_cons, add_mul]
    linarith only [ht, ih]

/-- Even the minimum allowed interpolation padding exceeds the entire shifted
    range of the encoded samples. Both channels must have a common bound D. -/
lemma step_moment {H : ℝ} {d : ℕ} {D : ℝ} {bs : List ZeroBox} {p : ℕ}
    (hlo : 20000000000 ≤ H) (hhi : H ≤ 40000000000) (hd : d ≤ 30)
    (hm : 10000000000 ≤ (bs.map (bandWeight H)).sum)
    (hD : 2 * (bs.map (moment gvKM_pos H p)).sum ≤ D ∧
          2 * (bs.map (moment gvKm_pos H p)).sum ≤ D) :
    10000000000 * ((9000000000 : ℝ)^p * (3 / 100000000000)) *
      (1/500000000 : ℝ)^p ≤ D * ptGridStep d ^ p := by
  have hs : 1/500000000 ≤ ptGridStep d := by
    unfold ptGridStep
    rw [le_div_iff₀ (by positivity : 0 < 64 * (2 : ℝ)^d)]
    have hp : (2 : ℝ)^d ≤ 2^30 := pow_le_pow_right₀ (by norm_num) hd
    linarith
  have h1 := (mul_le_mul_of_nonneg_right hm
      (by positivity : 0 ≤ (9000000000 : ℝ)^p * (3/100000000000))).trans (moment_lower hlo hhi p bs)
  have h2 : 10000000000 * ((9000000000 : ℝ)^p * (3/100000000000)) ≤ D := by
    linarith only [h1, hD.1, hD.2]
  exact mul_le_mul h2 (pow_le_pow_left₀ (by norm_num) hs p) (by positivity)
    (le_trans (by positivity) h2)

lemma cell_reject {H d j L B C : ℕ} (hL : B_ROT + C < L) (hB : B_ROT + C < B)
    (s0 s1 s2 s3 s4 s5 s6 s7 : ℕ × ℕ) :
    checkPointwiseScreenedCell H d j L B C s0 s1 s2 s3 s4 s5 s6 s7 = false := by
  have padding_too_large : ∀ a st p : ℕ, B_ROT + C < p →
      Nat.ble (Nat.add a (Nat.add st p)) (Nat.add B_ROT C) = false := by
    intro a st p hp
    apply Bool.eq_false_iff.mpr
    intro hh
    have hv : a + (st + p) ≤ B_ROT + C := Nat.ble_eq.mp hh
    omega
  have hlin : ∀ st, checkLinearCell st L C s3 s4 = false := by
    intro st
    unfold checkLinearCell
    dsimp only
    rw [padding_too_large _ _ _ hL]
    rfl
  have hbern : ∀ st v0 v1 v2 v3 v4 v5 v6 v7,
      checkBernstein7Channel st B C v0 v1 v2 v3 v4 v5 v6 v7 = false := by
    intro st v0 v1 v2 v3 v4 v5 v6 v7
    unfold checkBernstein7Channel
    dsimp only
    rw [padding_too_large _ _ _ hB]
    rfl
  simp only [checkPointwiseScreenedCell, hlin, checkBernstein7Leaf, hbern]
  rfl

theorem full_list_rejected {H d L B C : ℕ} {bs : List ZeroBox} {D2 D8 : ℝ}
    (hlo : 20000000000 ≤ (H : ℝ)) (hhi : (H : ℝ) ≤ 40000000000)
    (hd0 : 10 ≤ d) (hd : d ≤ 30)
    (hm : 10000000000 ≤ (bs.map (bandWeight H)).sum)
    (hD2 : 2 * (bs.map (moment gvKM_pos H 2)).sum ≤ D2 ∧
           2 * (bs.map (moment gvKm_pos H 2)).sum ≤ D2)
    (hD8 : 2 * (bs.map (moment gvKM_pos H 8)).sum ≤ D8 ∧
           2 * (bs.map (moment gvKm_pos H 8)).sum ≤ D8)
    (hc : (C : ℝ) / 2^30 ≤ 1)
    (hl : D2 * (ptGridStep d)^2 / 8 ≤ (L : ℝ) / 2^30)
    (hb : D8 * (ptGridStep d)^8 * (105 / 16 : ℝ)^2 / 40320 ≤ (B : ℝ) / 2^30)
    (grid : List (ℕ × ℕ)) :
    checkPointwiseScreenedLeaves H d L B C grid = false := by
  have l2 := step_moment hlo hhi hd hm hD2
  have l8 := step_moment hlo hhi hd hm hD8
  have hL : B_ROT + C < L := by
    unfold B_ROT
    have hc' : 4294967296 + (C : ℝ) < L := by linarith only [l2, hc, hl]
    exact_mod_cast hc'
  have hB : B_ROT + C < B := by
    unfold B_ROT
    have hc' : 4294967296 + (C : ℝ) < B := by linarith only [l8, hc, hb]
    exact_mod_cast hc'
  unfold checkPointwiseScreenedLeaves
  split
  · rename_i heq
    have hn : grid.length = 2 ^ d := by
      simpa [Nat.shiftLeft_eq] using Nat.eq_of_beq_eq_true heq
    have hn' : 8 ≤ grid.length := by
      rw [hn]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ d by omega)
    match grid with
    | s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: tail =>
      rw [checkPointwiseScreenedLeavesAux, cell_reject hL hB]
      rfl
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] | [_,_,_,_,_,_,_] =>
      simp at hn'
  · rfl

#print axioms full_list_rejected

open Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3BandlimitedWeighted

/-- Count the multiplicities of all boxes intersecting [10^10, 1.5 · 10^10]. -/
def intersectWeight (b : ZeroBox) : ℝ :=
  if b.lower ≤ 15000000000 ∧ 10000000000 ≤ b.upper then b.multiplicity else 0

def cost (H T : ℝ) (b : ZeroBox) : ℝ :=
  (b.multiplicity : ℝ) * boxHalfWidth b * gvBoxLipWeight H T b

lemma account_one {H T : ℝ} (hlo : 20000000000 ≤ H) (hhi : H ≤ 40000000000)
    (ht : 40 ≤ T) (b : ZeroBox) (ho : b.lower ≤ b.upper) :
    0 ≤ cost H T b ∧ intersectWeight b ≤ bandWeight H b + cost H T b := by
  have hpos : 0 < H := by linarith
  have hrad : 0 ≤ boxHalfWidth b := by
    unfold boxHalfWidth
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast ho)) (by norm_num)
  have hw : 1 / 1000000000 ≤ gvBoxLipWeight H T b := by
    unfold gvBoxLipWeight
    split
    · rename_i h1
      have h2 : 1 / 1000000000 ≤ T * (2 / H) := by
        rw [← mul_div_assoc, le_div_iff₀ hpos]
        linarith
      have hp : 0 < (b.lower : ℝ) := by linarith
      have ht0 : 0 < T := by linarith
      rw [mul_add]
      exact h2.trans ((le_add_of_nonneg_left (by positivity)).trans
        (le_add_of_nonneg_right (by positivity)))
    · linarith
  have hm : 0 ≤ (b.multiplicity : ℝ) := by positivity
  have hc : 0 ≤ cost H T b := mul_nonneg (mul_nonneg hm hrad) (by linarith)
  have hn : 0 ≤ bandWeight H b := by unfold bandWeight; split <;> positivity
  refine ⟨hc, ?_⟩
  unfold intersectWeight
  split
  · rename_i hi
    by_cases hs : boxHalfWidth b ≤ 1000000000
    · have hu : 10000000000 ≤ (b.upper : ℝ) := by exact_mod_cast hi.2
      have hl : (b.lower : ℝ) ≤ 15000000000 := by exact_mod_cast hi.1
      unfold boxHalfWidth at hs
      have hmid : boxMid b = ((b.lower : ℝ) + (b.upper : ℝ)) / 2 := by
        unfold boxMid; push_cast; ring
      have hboth : 9000000000 ≤ boxClampedMid H b ∧ boxClampedMid H b ≤ 16000000000 := by
        unfold boxClampedMid
        exact ⟨le_max_of_le_right (le_min (by linarith) (by linarith)),
          max_le (by norm_num) (min_le_of_right_le (by linarith))⟩
      rw [bandWeight, ite_eq_left hboth]
      exact le_add_of_nonneg_right hc
    · have hmul : 1 ≤ boxHalfWidth b * gvBoxLipWeight H T b := by
        linarith [mul_le_mul_of_nonneg_left hw hrad]
      refine le_trans ?_ (le_add_of_nonneg_left hn)
      unfold cost
      rw [mul_assoc]
      exact le_mul_of_one_le_right hm hmul
  · exact add_nonneg hn hc

lemma account_list {H T : ℝ} (hlo : 20000000000 ≤ H) (hhi : H ≤ 40000000000)
    (ht : 40 ≤ T) (bs : List ZeroBox) (ho : ∀ b ∈ bs, b.lower ≤ b.upper) :
    0 ≤ (bs.map (cost H T)).sum ∧
    (bs.map intersectWeight).sum ≤ (bs.map (bandWeight H)).sum + (bs.map (cost H T)).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have h := account_one hlo hhi ht b (ho b List.mem_cons_self)
    have h' := ih (fun z hz => ho z (List.mem_cons_of_mem _ hz))
    simp only [List.map_cons, List.sum_cons]
    exact ⟨add_nonneg h.1 h'.1, by linarith only [h.2, h'.2]⟩

/-- The count premise is external to this check. All other assumptions are
    taken from or weakened from the single-grid certificate interface.
    Its grid depth is at most 21. The exclusion below holds even through depth 30.
    Sigma = 2 is enough, since the interface requires every 1 < sigma ≤ 2. -/
theorem single_grid_obstruction {H d L B C : ℕ} {bs : List ZeroBox} {D2 D8 : ℝ}
    (hlo : 20000000000 ≤ (H : ℝ)) (hhi : (H : ℝ) ≤ 40000000000)
    (hd0 : 10 ≤ d) (hd : d ≤ 30)
    (hval : ValidWideZeroList 0 H bs)
    (hcount : 10000000001 ≤ (bs.map intersectWeight).sum)
    (hcap : (C : ℝ) / 2^30 +
         gvMidErrConstWeighted (H : ℝ) bs (Real.log ((10 ^ 19 : ℕ) : ℝ)) ≤ 9399 / 10000)
    (hD2 : 2 * (bs.map (moment gvKM_pos H 2)).sum ≤ D2 ∧
           2 * (bs.map (moment gvKm_pos H 2)).sum ≤ D2)
    (hD8 : 2 * (bs.map (moment gvKM_pos H 8)).sum ≤ D8 ∧
           2 * (bs.map (moment gvKm_pos H 8)).sum ≤ D8)
    (hl : D2 * (ptGridStep d)^2 / 8 ≤ (L : ℝ) / 2^30)
    (hb : D8 * (ptGridStep d)^8 * (105 / 16 : ℝ)^2 / 40320 ≤ (B : ℝ) / 2^30)
    (grid : List (ℕ × ℕ)) :
    checkPointwiseScreenedLeaves H d L B C grid = false := by
  let T := Real.log ((10 ^ 19 : ℕ) : ℝ)
  have ht : 40 ≤ T := by
    have h := ptGrid_t3_le_log_1e18
    have hm : Real.log ((10 ^ 18 : ℕ) : ℝ) ≤ T := Real.log_le_log (by norm_num) (by norm_num)
    exact le_trans (by unfold ptGridMid; norm_num) (h.trans hm)
  obtain ⟨hn, hc⟩ := account_list hlo hhi ht bs (fun b hb => (hval.2.2.1 b hb).1)
  change (C : ℝ) / 2^30 + 2 * (bs.map (cost H T)).sum ≤ 9399 / 10000 at hcap
  have hp : (0 : ℝ) ≤ C := by positivity
  exact full_list_rejected hlo hhi hd0 hd (by linarith only [hp, hcap, hc, hcount])
    hD2 hD8 (by linarith only [hn, hcap]) hl hb grid

#print axioms single_grid_obstruction
end
end GridReview
