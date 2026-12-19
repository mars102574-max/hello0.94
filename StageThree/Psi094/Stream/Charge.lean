import Psi094.Midpoint.Segment
import Opt.Stage3BandlimitedWeighted

/-! Exact accounting for varying row widths within one window. The Lipschitz
constant is taken at its left endpoint, but the widths are summed before any
rounding. A short window therefore incurs no fixed Q30 cost. -/
namespace Psi094.Stream
open Buthe Buthe.StageTwo Buthe.Opt.OneShotZeroBracket
open Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3BandlimitedWeighted
open Psi094.Midpoint
set_option autoImplicit false
set_option maxHeartbeats 500000

abbrev Rows := List (ℕ × ℕ)

def audit (lo hi d k : ℕ) (xs : Rows) : Bool :=
  xs.all fun p =>
    Nat.blt (Nat.mul lo d) p.1 && Nat.blt p.1 p.2 &&
    Nat.ble p.2 (Nat.mul hi d) && Nat.ble p.2 (Nat.add p.1 k)

def total (xs : Rows) : ℕ := (xs.map fun p => p.2 - p.1).sum

noncomputable def factor (lo H : ℝ) : ℝ := 44 * (2/lo + 2/H) + (4/lo^2 + 200/H^2)

noncomputable def cost (lo d W : ℕ) (H : ℝ) : ℝ := (W:ℝ)/d * factor lo H

theorem check {lo hi d k : ℕ} {xs : Rows} (h : audit lo hi d k xs = true)
    {p : ℕ × ℕ} (hp : p ∈ xs) :
    lo*d < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ hi*d ∧ p.2 ≤ p.1+k := by
  have hv := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at hv
  exact ⟨hv.1.1.1,hv.1.1.2,hv.1.2,hv.2⟩

theorem segment {lo hi d k : ℕ} {xs : Rows} (hd : 0 < d) (hle : lo ≤ hi)
    (hv : ValidWideZeroList lo hi (xs.map (wideBoxOfRat d)))
    (hg : audit lo hi d k xs = true) :
    Segment ((k:ℝ)/d) lo hi (xs.map (wideBoxOfRat d)) :=
  of_rows hd hle hv fun _ hp =>
    let h := check hg hp
    ⟨h.1,h.2.2⟩

theorem weight {H T L : ℝ} {b : ZeroBox} (hH : 0 < H) (ht : T ≤ 44)
    (hl : 1 ≤ L) (hb : L ≤ (b.lower:ℝ)) :
    gvBoxLipWeight H T b ≤ factor L H := by
  have hp : 0 < L := lt_of_lt_of_le zero_lt_one hl
  have hq : 0 < (b.lower:ℝ) := hp.trans_le hb
  rw [gvBoxLipWeight,ite_eq_left (hl.trans hb),factor]
  exact add_le_add (mul_le_mul ht (add_le_add_left (by gcongr : 2/(b.lower:ℝ) ≤ 2/L) _)
    (by positivity) (by norm_num)) (by gcongr)

theorem row {lo d : ℕ} {p : ℕ × ℕ} {H T : ℝ} (hd : 0 < d) (hl : 1 ≤ lo)
    (hH : 0 < H) (ht : T ≤ 44) (ha : lo*d < p.1) (hz : p.1 < p.2) :
    let b := wideBoxOfRat d p
    2 * ((b.multiplicity:ℝ) * boxHalfWidth b * gvBoxLipWeight H T b) ≤
      cost lo d (p.2 - p.1) H := by
  let b := wideBoxOfRat d p
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hb : (lo:ℝ) ≤ b.lower := by
    simp only [b,wideBoxOfRat]
    push_cast
    exact (le_div_iff₀ hd').mpr (by exact_mod_cast ha.le)
  have hw := weight hH ht (by exact_mod_cast hl : (1:ℝ) ≤ lo) hb
  have hwid : boxHalfWidth b = (↑(p.2-p.1):ℝ)/d/2 := by
    simp only [b,wideBoxOfRat,boxHalfWidth,Nat.cast_sub hz.le]
    push_cast
    rw [← sub_div]
  change 2 * ((b.multiplicity:ℝ) * boxHalfWidth b * gvBoxLipWeight H T b) ≤ _
  rw [show b.multiplicity = 1 from rfl,Nat.cast_one,one_mul,hwid,cost]
  linarith only [mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (↑(p.2-p.1):ℝ)/d)]

theorem bound {lo hi d k W : ℕ} {xs : Rows} {H T : ℝ}
    (hd : 0 < d) (hl : 1 ≤ lo) (hH : 0 < H) (ht : T ≤ 44)
    (hg : audit lo hi d k xs = true) (hw : total xs = W) :
    gvMidErrConstWeighted H (xs.map (wideBoxOfRat d)) T ≤ cost lo d W H := by
  subst W
  induction xs with
  | nil => simp [gvMidErrConstWeighted,cost,total]
  | cons p ps ih =>
    obtain ⟨h1,h2,_⟩ := check hg List.mem_cons_self
    have hs := row hd hl hH ht h1 h2
    have ht' := ih (Bool.and_eq_true _ _ |>.mp hg |>.2)
    simp only [gvMidErrConstWeighted,List.map_cons,List.sum_cons,mul_add] at ht' ⊢
    have he : cost lo d (total (p::ps)) H =
        cost lo d (p.2-p.1) H + cost lo d (total ps) H := by
      simp only [cost,total,List.map_cons,List.sum_cons,Nat.cast_add,add_div,add_mul]
    rw [he]
    exact add_le_add hs ht'

#print axioms segment
#print axioms bound
end Psi094.Stream
