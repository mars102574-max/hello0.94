import Psi094.Weight.Pair
import Psi094.Tail.EndToEnd

/-! A top-decade criterion using only rational weights and phases.
A proof of the continuous inequality and a complete valid prefix are
still required. The tail, the change of kernel and the line shift have
already been charged in the numerical constants. -/
namespace Psi094.Weight
open Buthe Buthe.Opt.OneShotZeroBracket Buthe.Opt.Stage3ExplicitFormula
open Buthe.Opt.Stage3Bandlimited Buthe.Opt.Stage3BandlimitedFormula
open Buthe.Opt.Stage3BandlimitedMain Buthe.Opt.Stage3BandlimitedCert
open Buthe.Opt.Stage3BandlimitedKernel Buthe.Opt.Stage3BandlimitedEndToEnd
open Psi094.Tail
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

def Criterion (H A : ℕ) (B : ℝ) : Prop :=
  ∀ {den limQ30 : ℕ}, 0 < den → ∀ {bs : List MidErrBand},
    (∀ b ∈ bs, b.Good den) →
    ValidWideZeroList 0 A ((bs.flatMap MidErrBand.rows).map (wideBoxOfRat den)) →
    checkGVMidErrWeightedRatQ30 H 44 den limQ30 (bs.map MidErrBand.virtualBox) = true →
    (∀ x : ℝ, ((10 ^ 18 : ℕ) : ℝ) < x → x ≤ ((10 ^ 19 : ℕ) : ℝ) →
      demand H ((bs.flatMap MidErrBand.rows).map (wideBoxOfRat den)) x +
        (limQ30:ℝ) / (2:ℝ)^30 ≤ B) →
    Buthe.PsiBoundOn (10 ^ 18) (10 ^ 19)

theorem criterion {H A : ℕ} {B C E : ℝ}
    (hH : 20000000000 ≤ (H:ℝ)) (hr : Reduction H A C)
    (he : 2*((positive A).card:ℝ)*rate H ≤ E)
    (hb : B+E ≤ C) : Criterion H A B := by
  intro den lim hd bs hg hv hm hs
  refine hr hd hg hv hm ?_
  intro x hx hu
  have hx3 : 3 ≤ x := le_trans (by norm_num) hx.le
  obtain ⟨h1,h2⟩ := pair_bound hH hx3 hv
  have h3 := hs x hx hu
  dsimp only
  constructor <;> linarith only [h1,h2,h3,he,hb]

theorem bound365 :
    2*((positive 36500000000).card:ℝ)*rate 37500000000 ≤ 52/10^9 := by
  have hn : ((positive 36500000000).card:ℝ) ≤ 124796349217 := by
    exact_mod_cast Numbers.count36500000000.2
  unfold rate
  linarith

theorem bound375 {A : ℕ} (ha : A ≤ 37500000000) :
    2*((positive A).card:ℝ)*rate 37500000000 ≤ 54/10^9 := by
  have hn : ((positive A).card:ℝ) ≤ 128376742783 := by
    exact_mod_cast (Finset.card_le_card (positive_mono ha)).trans Numbers.count37500000000.2
  unfold rate
  linarith

theorem bound350 {A : ℕ} (ha : A ≤ 35000000000) :
    2*((positive A).card:ℝ)*rate 35000000000 ≤ 54/10^9 := by
  have hn : ((positive A).card:ℝ) ≤ 119433973787 := by
    exact_mod_cast (Finset.card_le_card (positive_mono ha)).trans Numbers.count35000000000.2
  unfold rate
  linarith

theorem to365 : Criterion 37500000000 36500000000 (930033358 / 10^9) :=
  criterion (E:=52/10^9) (by norm_num) list_to_365 (by simpa using bound365) (by norm_num)

theorem to370 : Criterion 37500000000 37000000000 (937383924 / 10^9) :=
  criterion (E:=54/10^9) (by norm_num) list_to_370
    (by simpa using bound375 (A:=37000000000) (by decide)) (by norm_num)

theorem to374 : Criterion 37500000000 37400000000 (939783784 / 10^9) :=
  criterion (E:=54/10^9) (by norm_num) list_to_374
    (by simpa using bound375 (A:=37400000000) (by decide)) (by norm_num)

theorem to341 : Criterion 35000000000 34100000000 (930783302 / 10^9) :=
  criterion (E:=54/10^9) (by norm_num) list_to_341
    (by simpa using bound350 (A:=34100000000) (by decide)) (by norm_num)

#print axioms bound365
#print axioms to365
#print axioms to370
#print axioms to374
#print axioms to341
end
end Psi094.Weight
