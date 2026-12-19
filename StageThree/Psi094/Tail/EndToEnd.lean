import Psi094.Tail.Grouped
import Psi094.Tail.Top375
import Psi094.Tail.Top350

/-! Top decade: explicit, rigorous tradeoff between the largest listed ordinate A
    and the remaining budget B. A list up to A, a grouped midpoint certificate,
    and the two pointwise sums are still required. -/
namespace Psi094.Tail
open Buthe Buthe.Opt.OneShotZeroBracket Buthe.Opt.Stage3ExplicitFormula
open Buthe.Opt.Stage3Bandlimited Buthe.Opt.Stage3BandlimitedFormula
open Buthe.Opt.Stage3BandlimitedMain Buthe.Opt.Stage3BandlimitedCert
open Buthe.Opt.Stage3BandlimitedKernel Buthe.Opt.Stage3BandlimitedEndToEnd

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- A conditional reduction. B is what remains after both the contour and
    the unlisted end of the spectrum have been charged. -/
def Reduction (H A : ℕ) (B : ℝ) : Prop :=
  ∀ {den limQ30 : ℕ}, 0 < den → ∀ {bs : List MidErrBand},
    (∀ b ∈ bs, b.Good den) →
    ValidWideZeroList 0 A ((bs.flatMap MidErrBand.rows).map (wideBoxOfRat den)) →
    checkGVMidErrWeightedRatQ30 H 44 den limQ30 (bs.map MidErrBand.virtualBox) = true →
    (∀ x : ℝ, ((10 ^ 18 : ℕ) : ℝ) < x → x ≤ ((10 ^ 19 : ℕ) : ℝ) →
      let σ := 1 + 1 / Real.log x
      let boxes := (bs.flatMap MidErrBand.rows).map (wideBoxOfRat den)
      let err := (limQ30 : ℝ) / (2:ℝ)^30
      Real.sqrt x * (bernPos (2 * Real.pi / (H : ℝ)) - 1) -
          gvBoxSumM σ (H : ℝ) x boxes + err ≤ B ∧
      Real.sqrt x * (1 - bernNeg (2 * Real.pi / (H : ℝ))) +
          gvBoxSumm σ (H : ℝ) x boxes + err ≤ B) →
    Buthe.PsiBoundOn (10 ^ 18) (10 ^ 19)

theorem reduce {H A : ℕ} {B E : ℝ}
    (h1 : 20000000000 ≤ (H:ℝ)) (h2 : (H:ℝ) ≤ 40000000000)
    (ha : A ≤ H) (he : Charge H A H E) (hb : B + E ≤ 9399/10000) :
    Reduction H A B := by
  intro den lim hden bs hg hv hm hs
  refine grouped_psi ha he h1 h2 hden hg hv hm ?_
  intro x hl hu
  obtain ⟨hm',hn'⟩ := hs x hl hu
  exact ⟨(add_le_add hm' (le_refl E)).trans hb, (add_le_add hn' (le_refl E)).trans hb⟩

theorem list_to_365 : Reduction 37500000000 36500000000 (930033410 / 10^9) :=
  reduce (by norm_num) (by norm_num) (by decide) Top375.bounded_1000000000 (by norm_num)

theorem list_to_370 : Reduction 37500000000 37000000000 (937383978 / 10^9) :=
  reduce (by norm_num) (by norm_num) (by decide) Top375.bounded_500000000 (by norm_num)

theorem list_to_373 : Reduction 37500000000 37300000000 (939474110 / 10^9) :=
  reduce (by norm_num) (by norm_num) (by decide) Top375.bounded_200000000 (by norm_num)

theorem list_to_374 : Reduction 37500000000 37400000000 (939783838 / 10^9) :=
  reduce (by norm_num) (by norm_num) (by decide) Top375.bounded_100000000 (by norm_num)

theorem list_to_341 : Reduction 35000000000 34100000000 (930783356 / 10^9) :=
  reduce (by norm_num) (by norm_num) (by decide) Top350.bounded_900000000 (by norm_num)

theorem list_to_3455 : Reduction 35000000000 34550000000 (937582577 / 10^9) :=
  reduce (by norm_num) (by norm_num) (by decide) Top350.bounded_450000000 (by norm_num)

theorem list_to_3482 : Reduction 35000000000 34820000000 (939511181 / 10^9) :=
  reduce (by norm_num) (by norm_num) (by decide) Top350.bounded_180000000 (by norm_num)

theorem list_to_3491 : Reduction 35000000000 34910000000 (939795310 / 10^9) :=
  reduce (by norm_num) (by norm_num) (by decide) Top350.bounded_90000000 (by norm_num)

#print axioms list_to_365
#print axioms list_to_370
#print axioms list_to_373
#print axioms list_to_374
#print axioms list_to_341
#print axioms list_to_3455
#print axioms list_to_3482
#print axioms list_to_3491

end
end Psi094.Tail
