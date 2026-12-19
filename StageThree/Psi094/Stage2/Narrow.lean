import Psi094.Stage2.H375N.ClosedWindow

/-! Width and midpoint cost of the narrow top window. This estimate is
direct on all 172 rows, avoiding a per-band quantization floor. -/
namespace Psi094.Stage2.Narrow
open Buthe Buthe.StageTwo Buthe.Opt.OneShotZeroBracket
open Buthe.Opt.Stage3BandlimitedEndToEnd Buthe.Opt.Stage3BandlimitedWeighted
open Buthe.Opt.Stage3ExplicitFormula
open Generated.Psi094.Stage2.H375N
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

def rows := [SincTuring.w0_band,SincTuring.w1_band,SincTuring.w2_band].flatMap MidErrBand.rows
def d : ℕ := 1048576
def boxes := rows.map (wideBoxOfRat d)
def narrow (p : ℕ × ℕ) : Prop :=
  37499999952*d < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ p.1 + 4 ∧ p.2 ≤ 37500000000*d
instance (p : ℕ × ℕ) : Decidable (narrow p) := by unfold narrow; infer_instance

theorem verified : ValidWideZeroList 37499999952 37500000000 boxes :=
  ClosedWindow.multiwindow_batch_closed.1
theorem row_count : rows.length = 172 := by decide +kernel
theorem count : ZetaWindow.count (37499999952 : ℝ) (37500000000 : ℝ) = 172 :=
  ClosedWindow.multiwindow_batch_closed.2.1.trans row_count

theorem all_narrow : ∀ p ∈ rows, narrow p := by decide +kernel

private lemma cost {b : ZeroBox} (hb : b ∈ boxes)
    {T : ℝ} (hT : T ≤ 44) :
    (b.multiplicity:ℝ) * boxHalfWidth b * gvBoxLipWeight 37500000000 T b ≤
      (2 / 1048576) * (5 / 10^9) := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
  obtain ⟨ha,hab,hw,_⟩ := all_narrow p hp
  have had : (37499999952:ℝ)*1048576 < (p.1:ℝ) := by unfold d at ha;exact_mod_cast ha
  have hab' : (p.1:ℝ) < (p.2:ℝ) := by exact_mod_cast hab
  have hw' : (p.2:ℝ) ≤ (p.1:ℝ)+4 := by exact_mod_cast hw
  set v := wideBoxOfRat d p
  have hlo : 37000000000 ≤ (v.lower:ℝ) := by
    simp only [v,wideBoxOfRat,d]
    push_cast
    linarith
  have hrad : 0 ≤ boxHalfWidth v ∧ boxHalfWidth v ≤ 2/1048576 := by
    simp only [v,wideBoxOfRat,boxHalfWidth,d]
    push_cast
    constructor <;> linarith
  have hwt : gvBoxLipWeight 37500000000 T v ≤ 5/10^9 := by
    rw [gvBoxLipWeight,ite_eq_left (by linarith : 1 ≤ (v.lower:ℝ))]
    have hv : 0 < (v.lower:ℝ) := by linarith
    have h1 : 2/(v.lower:ℝ) ≤ 2/37000000000 := by gcongr
    have h2 : 4/(v.lower:ℝ)^2 ≤ 4/37000000000^2 := by gcongr
    have ht := mul_le_mul_of_nonneg_right hT
      (show (0:ℝ) ≤ 2/(v.lower:ℝ)+2/37500000000 by positivity)
    linarith only [h1,h2,ht]
  rw [show v.multiplicity = 1 from rfl,Nat.cast_one,one_mul]
  exact le_trans (mul_le_mul_of_nonneg_left hwt hrad.1)
    (mul_le_mul_of_nonneg_right hrad.2 (by norm_num))

theorem midpoint {T : ℝ} (hT : T ≤ 44) :
    gvMidErrConstWeighted 37500000000 boxes T ≤ 33/10^13 := by
  unfold gvMidErrConstWeighted
  have hlen : boxes.length = 172 := by rw [boxes,List.length_map,row_count]
  have hsum {xs : List ZeroBox} (h : ∀ b ∈ xs, b ∈ boxes) :
      (xs.map fun b => (b.multiplicity:ℝ) * boxHalfWidth b * gvBoxLipWeight 37500000000 T b).sum ≤
        xs.length * ((2/1048576)*(5/10^9):ℝ) := by
    induction xs with
    | nil => simp
    | cons b xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm (_*_)]
      exact add_le_add (ih (fun x hx => h _ (List.mem_cons_of_mem _ hx)))
        (cost (h _ List.mem_cons_self) hT)
  have ht := hsum (xs:=boxes) (fun _ h => h)
  rw [hlen] at ht
  push_cast at ht
  linarith only [ht]

#print axioms verified
#print axioms count
#print axioms all_narrow
#print axioms midpoint
end Psi094.Stage2.Narrow
