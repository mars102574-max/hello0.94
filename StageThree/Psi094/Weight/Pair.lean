import Psi094.Weight.Sweep
import Psi094.Weight.Static

/-! Pair the two directions before applying any absolute values.
The common real taper enters the joint bound with a minus sign. -/
namespace Psi094.Weight
open Complex Buthe Buthe.Opt.Stage3Bandlimited Buthe.Opt.Stage3BandlimitedFormula
open Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3BandlimitedMain
open Buthe.Opt.Stage3BandlimitedCert Psi094.Tail
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

def tilt (H γ : ℝ) : ℂ := ((piC*(1-γ/H)/H:ℝ):ℂ)

def demand (H : ℝ) (bs : List ZeroBox) (x : ℝ) : ℝ :=
  Real.sqrt x * (piC/H) + |sweep H (Real.log x) bs (frozen 0 H)| -
    sweep H (Real.log x) bs (tilt H)

lemma sweep_add (H t : ℝ) (a b : ℝ → ℂ) (bs : List ZeroBox) :
    sweep H t bs (fun y => a y+b y) = sweep H t bs a + sweep H t bs b := by
  induction bs with
  | nil => simp [sweep]
  | cons v vs ih =>
    simp only [sweep,List.map_cons,List.sum_cons,mul_add] at ih ⊢
    rw [ih]
    simp only [wave,mul_add,add_re]
    ring

lemma sweep_neg (H t : ℝ) (a : ℝ → ℂ) (bs : List ZeroBox) :
    sweep H t bs (fun y => -a y) = -sweep H t bs a := by
  induction bs with
  | nil => simp [sweep]
  | cons v vs ih =>
    simp only [sweep,List.map_cons,List.sum_cons,mul_add] at ih ⊢
    rw [ih]
    simp only [wave,mul_neg,neg_re]
    ring

theorem split_sweep (H t : ℝ) (bs : List ZeroBox) :
    sweep H t bs (frozen piC H) = sweep H t bs (frozen 0 H) + sweep H t bs (tilt H) ∧
    sweep H t bs (frozen (-piC) H) = sweep H t bs (frozen 0 H) - sweep H t bs (tilt H) := by
  have hu : frozen piC H = fun y => frozen 0 H y + tilt H y := by
    funext y
    simp only [frozen,tilt,ofReal_div,ofReal_mul,ofReal_sub,ofReal_one,ofReal_zero]
    ring
  have hl : frozen (-piC) H = fun y => frozen 0 H y + -tilt H y := by
    funext y
    simp only [frozen,tilt,ofReal_div,ofReal_mul,ofReal_sub,ofReal_one,ofReal_zero,ofReal_neg]
    ring
  rw [hu,hl,sweep_add,sweep_add,sweep_neg,sub_eq_add_neg]
  exact ⟨rfl,rfl⟩

theorem pair_bound {H x : ℝ} {A : ℕ} {bs : List ZeroBox}
    (hH : 20000000000 ≤ H) (hx : 3 ≤ x) (hv : ValidWideZeroList 0 A bs) :
    let σ := 1 + 1 / Real.log x
    let bound := demand H bs x + 2*((positive A).card:ℝ)*rate H
    Real.sqrt x * (bernPos (2 * Real.pi/H) - 1) - gvBoxSumM σ H x bs ≤ bound ∧
    Real.sqrt x * (1 - bernNeg (2 * Real.pi/H)) + gvBoxSumm σ H x bs ≤ bound := by
  obtain ⟨hs,hs2⟩ := sigma hx
  obtain ⟨hu,hl⟩ := sweep_error (x:=x) (show 200 ≤ H by linarith) hs hs2 hv
  obtain ⟨he1,he2⟩ := split_sweep H (Real.log x) bs
  rw [he1] at hu
  rw [he2] at hl
  obtain ⟨hm,hp⟩ := static_rate hH
  dsimp only [demand]
  constructor
  · linarith only [(abs_le.mp hu).1,
      mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg x),
      neg_le_abs (sweep H (Real.log x) bs (frozen 0 H))]
  · linarith only [(abs_le.mp hl).2,
      mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg x),
      le_abs_self (sweep H (Real.log x) bs (frozen 0 H))]

#print axioms pair_bound
end
end Psi094.Weight
