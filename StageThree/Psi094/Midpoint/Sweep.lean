import Psi094.Midpoint.Segment
import Psi094.Midpoint.Envelope
import Psi094.Weight.EndToEnd

/-! Top-decade theorem using one paired Fourier inequality. No list of
virtual boxes, rounded row costs or externally supplied counts is used. -/
namespace Psi094.Midpoint
open Buthe Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3BandlimitedWeighted
open Buthe.Opt.Stage3BandlimitedEndToEnd Psi094.Tail Psi094.Weight
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

def OnDecade (H : ℕ) (xs : List ZeroBox) (B : ℝ) : Prop :=
  ∀ x : ℝ, ((10^18:ℕ):ℝ) < x → x ≤ ((10^19:ℕ):ℝ) → demand H xs x ≤ B

def Enough (H A : ℕ) (δ B : ℝ) : Prop :=
  ∀ {xs : List ZeroBox}, Segment δ 1146 A xs →
    OnDecade H (first1146++xs) B → Buthe.PsiBoundOn (10^18) (10^19)

theorem reduce {H A : ℕ} {δ E B R : ℝ}
    (hH : 20000000000 ≤ (H:ℝ)) (hh : (H:ℝ) ≤ 40000000000)
    (ha : A ≤ H) (he : Charge H A H E)
    (hm : mass A ≤ 38527289/1000000) (hn : ((positive A).card:ℝ)/H ≤ 343/100)
    (hr : 2*((positive A).card:ℝ)*rate H ≤ R)
    (hd : 1/(2:ℝ)^64 ≤ δ) (hd1 : δ ≤ 1)
    (hb : B + R + (1/10^12 + 3697*δ) + E ≤ 9399/10000) :
    Enough H A δ B := by
  intro xs hs ho
  obtain ⟨hv,hf⟩ := complete hd hs
  have hl : Real.log ((10^19:ℕ):ℝ) ≤ 44 := by
    have h := log_1e19_le_gv_tHi
    push_cast at *
    linarith
  have hmid := numeric (by linarith : 2000 ≤ (H:ℝ)) hl
    (le_trans (by norm_num) hd) hd1 hv hf hm hn
  refine weighted_psi ha he hH hh hv ?_
  intro x hx hu
  have hx3 : 3 ≤ x := le_trans (by norm_num) hx.le
  have hh' := ho x hx hu
  obtain ⟨h1,h2⟩ := pair_bound hH hx3 hv
  dsimp only
  constructor <;> linarith only [h1,h2,hh',hmid,hb,hr]

theorem density375 {A : ℕ} (ha : A ≤ 37500000000) :
    ((positive A).card:ℝ)/37500000000 ≤ 343/100 := by
  have hn : ((positive A).card:ℝ) ≤ 128376742783 := by
    exact_mod_cast (Finset.card_le_card (positive_mono ha)).trans Numbers.count37500000000.2
  linarith

theorem density350 {A : ℕ} (ha : A ≤ 35000000000) :
    ((positive A).card:ℝ)/35000000000 ≤ 343/100 := by
  have hn : ((positive A).card:ℝ) ≤ 119433973787 := by
    exact_mod_cast (Finset.card_le_card (positive_mono ha)).trans Numbers.count35000000000.2
  linarith

theorem empty_charge (H : ℕ) : Charge H H H 0 := by
  intro σ x _ _ _
  simp

#print axioms reduce
end
end Psi094.Midpoint
