import Psi094.Midpoint.Lip
import Opt.Stage3BandlimitedEndToEnd

/-! No dependence on rows, groups or rounding precision remains in this
bound. The two global numerical inputs are an inverse moment and N(A)/H. -/
namespace Psi094.Midpoint
open Finset Complex Buthe Buthe.Opt.Stage3ExplicitFormula
open Buthe.Opt.Stage3BandlimitedWeighted Buthe.Opt.Stage3BandlimitedEndToEnd
open Psi094.Tail OAI.NumberTheory.ExtendedRiemannHypothesis
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

lemma small_bound (A : ℕ) : (∑ i ∈ positive A, small i) ≤ 1/10^12 := by
  have hs : (positive A).filter (fun i => ¬1146 < ordinate i) ⊆ positive 2000 := by
    intro i hi
    obtain ⟨hp,hn⟩ := mem_filter.mp hi
    refine mem_positive.mpr ⟨(mem_positive.mp hp).1,?_⟩
    change ordinate i ≤ ((2000:ℕ):ℝ)
    exact (le_of_not_gt hn).trans (by norm_num)
  have hc := (card_le_card hs).trans Numbers.count2000.2
  have hc' : (((positive A).filter (fun i => ¬1146 < ordinate i)).card:ℝ) ≤ 1540 := by
    exact_mod_cast hc
  have he (i : Z) : small i = if ¬1146 < ordinate i then 1/10^16 else 0 := by
    by_cases h : 1146 < ordinate i <;> simp only [small,h, ↓reduceIte,not_true_eq_false,not_false_eq_true]
  simp_rw [he]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  linarith

theorem envelope {H T δ : ℝ} {A : ℕ} {bs : List ZeroBox}
    (hH : 2000 ≤ H) (ht : T ≤ 44) (hd : 0 ≤ δ) (hd1 : δ ≤ 1)
    (hv : ValidWideZeroList 0 A bs) (hf : ∀ b ∈ bs, Fine δ b) :
    gvMidErrConstWeighted H bs T ≤ 1/10^12+
      δ*(881/10)*(mass A + ((positive A).card:ℝ)/H) := by
  have h := transfer (f:=fun b => width b * gvBoxLipWeight H T b)
      (g:=fun i => small i+δ*(881/10)*(invHeight i+1/H)) hv (by
    intro b hb i _ hc
    have h0 : 0 ≤ width b := sub_nonneg.mpr (by exact_mod_cast (hv.2.2.1 b hb).1)
    exact local_bound hH ht hd hd1 h0 (hf b hb) hc)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one_div] at h
  have he (l : List ZeroBox) : gvMidErrConstWeighted H l T =
      (l.map fun b => (b.multiplicity:ℝ) * (width b * gvBoxLipWeight H T b)).sum := by
    induction l with
    | nil => simp [gvMidErrConstWeighted]
    | cons b l ih =>
      simp only [gvMidErrConstWeighted,List.map_cons,List.sum_cons,mul_add] at ih ⊢
      rw [ih,boxHalfWidth,width]
      ring
  rw [he]
  exact h.trans (add_le_add (small_bound A) le_rfl)

theorem numeric {H T δ : ℝ} {A : ℕ} {bs : List ZeroBox}
    (hH : 2000 ≤ H) (ht : T ≤ 44) (hd : 0 ≤ δ) (hd1 : δ ≤ 1)
    (hv : ValidWideZeroList 0 A bs) (hf : ∀ b ∈ bs, Fine δ b)
    (hm : mass A ≤ 38527289/1000000) (hn : ((positive A).card:ℝ)/H ≤ 343/100) :
    gvMidErrConstWeighted H bs T ≤ 1/10^12 + 3697*δ := by
  refine (envelope hH ht hd hd1 hv hf).trans (add_le_add le_rfl ?_)
  have h := mul_le_mul_of_nonneg_left (add_le_add hm hn)
    (show 0 ≤ δ*(881/10) by positivity)
  exact h.trans (by linarith)

#print axioms numeric
end
end Psi094.Midpoint
