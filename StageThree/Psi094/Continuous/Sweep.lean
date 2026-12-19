import Psi094.Continuous.Wave

namespace Psi094.Continuous
open Buthe Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3BandlimitedCert
open Buthe.Opt.Stage3BandlimitedMain Psi094.Weight Psi094.Tail
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem sum_error {x h H p : ℝ} (hx : 0 < x) (hu : x < 1)
    (hh : 0 ≤ h) (hH : 0 < H) (hp : |p| ≤ 4) (t : ℝ) (bs : List ZeroBox) :
    |combine x h t (fun u => sweep H u bs (frozen p H)) - sweep H t bs (frozen p H)| ≤
      8 * (bs.map fun b => (b.multiplicity:ℝ)).sum * unitCost h H := by
  induction bs with
  | nil => simp [sweep,combine]
  | cons b bs ih =>
    set y := boxClampedMid H b
    have hy0 : 0 ≤ y := le_max_left _ _
    have hy : y ≤ H := max_le hH.le (min_le_left _ _)
    have hw := wave_error hx hu hh hH hp hy0 hy t
    have hh' := mul_le_mul_of_nonneg_left hw (by positivity : (0:ℝ) ≤ 2*b.multiplicity)
    have hn : |(2:ℝ)*b.multiplicity| = 2*b.multiplicity := abs_of_nonneg (by positivity)
    rw [← hn] at hh'
    rw [← abs_mul,hn] at hh'
    have e (u : ℝ) : sweep H u (b::bs) (frozen p H) =
        2*(b.multiplicity:ℝ)*wave u y (frozen p H y) + sweep H u bs (frozen p H) := by
      simp only [sweep,List.map_cons,List.sum_cons,mul_add,mul_assoc,y]
    simp only [e,List.map_cons,List.sum_cons]
    rw [combine_add,add_sub_add_comm,← mul_sub]
    exact (abs_add_le _ _).trans ((add_le_add hh' ih).trans (by ring_nf; exact le_rfl))

theorem budget {H h N : ℝ}
    (hh : 0 ≤ h) (hs : h ≤ 1/2^35) (hH : 0 < H) (ht : H ≤ 37500000000)
    (hn : N ≤ 128376742783) :
    8 * N * unitCost h H ≤ 1/1000000 := by
  have hp := pow_le_pow_left₀ (mul_nonneg hh hH.le)
    (mul_le_mul hs ht hH.le (by norm_num)) 31
  unfold unitCost
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 8))
    (mul_le_mul (div_le_div_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 557551170)) hp
      (by positivity) (by positivity)) (by positivity) (by positivity)).trans ?_
  norm_num

theorem sweep_cell {x h H p : ℝ} {A : ℕ} {bs : List ZeroBox}
    (hx : 0 < x) (hu : x < 1)
    (hh : 0 ≤ h) (hs : h ≤ 1/2^35) (hH : 0 < H) (ht : H ≤ 37500000000)
    (hp : |p| ≤ 4) (ha : A ≤ 37500000000) (hv : ValidWideZeroList 0 A bs) (t : ℝ) :
    |combine x h t (fun u => sweep H u bs (frozen p H)) - sweep H t bs (frozen p H)| ≤
      1/1000000 := by
  have hc : ((positive A).card:ℝ) = (bs.map fun v => (v.multiplicity:ℝ)).sum := by
    rw [positive,card_pos_zerosUpTo_of_validWideZeroList hv]
    simp [Function.comp_def]
  refine (sum_error hx hu hh hH hp t bs).trans (budget hh hs hH ht ?_)
  rw [← hc]
  exact_mod_cast (Finset.card_le_card (positive_mono ha)).trans Numbers.count37500000000.2

#print axioms budget
#print axioms sweep_cell
end
end Psi094.Continuous
