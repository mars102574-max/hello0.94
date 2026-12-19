import Psi094.EM.Bracket
import Psi094.Midpoint.Segment
import Opt.MidRange1e8.Stage2PrefixEndToEnd

/-! Reuse only a certified count. The new intervals do not have to be
nested inside any of the old, coarser intervals. Every new pair of
endpoints has an independent sign proof. -/
namespace Psi094.EM
open Buthe Buthe.StageTwo Buthe.Opt.OneShotZeroBracket
open Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage2ClosedWindowDemo
open Buthe.Opt.MidRange1e8.Stage2PrefixEndToEnd Psi094.Midpoint
set_option autoImplicit false
set_option maxHeartbeats 700000

abbrev unit20 : Nat := 2^20

def goodPair (l u k : Nat) (p : Nat × Nat) : Bool :=
  Nat.blt (l*unit20) p.1 && Nat.ble p.2 (u*unit20) && Nat.ble p.2 (p.1+k)

def geom (l u k : Nat) (xs : List (Nat × Nat)) : Bool :=
  checkOneShotGeomAux (l*unit20) (u*unit20) xs && xs.all (goodPair l u k)

theorem join {xs ys : List (Nat × Nat)} (hx : ∀ q ∈ xs, HasRoot q)
    (hy : ∀ q ∈ ys, HasRoot q) : ∀ q ∈ xs++ys, HasRoot q := by
  intro q hq
  exact (List.mem_append.mp hq).elim (hx q) (hy q)

theorem make_segment {l u k n : Nat} {xs : List (Nat × Nat)}
    (h : l ≤ u) (hg : geom l u k xs = true) (hz : ∀ q ∈ xs, HasRoot q)
    (hc : ZetaWindow.count (l:ℝ) (u:ℝ) = n) (hn : xs.length = n) :
    Segment ((k:ℝ)/unit20) l u (xs.map (wideBoxOfRat unit20)) := by
  rw [geom,Bool.and_eq_true] at hg
  obtain ⟨ho,ha⟩ := hg
  have hv := validWideZeroList_of_oneShot (lo:=l) (hi:=u) (den:=unit20)
    (by decide) ho hz (hc.trans hn.symm).le
  refine of_rows (by decide) h hv ?_
  intro p hp
  have ht := List.all_eq_true.mp ha p hp
  simp only [goodPair,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at ht
  exact ⟨ht.1.1,ht.1.2,ht.2⟩

theorem cnt54 : ZetaWindow.count ((1146:ℕ):ℝ) ((1210:ℕ):ℝ) = 54 := by
  simpa using closedWindow_1146_1210_full54.2.1

theorem cnt695 : ZetaWindow.count ((1210:ℕ):ℝ) ((2000:ℕ):ℝ) = 695 := by
  have ha : ZetaWindow.count 0 1210 = 822 := glued_0_1210_validWideZeroList.2
  have hb : ZetaWindow.count 0 2000 = 1517 := glued_0_2000_validWideZeroList.2
  rw [← ZetaWindow.count_append (by norm_num : (0:ℝ) ≤ 1210) (by norm_num : (1210:ℝ) ≤ 2000)] at hb
  push_cast
  omega

theorem cnt749 : ZetaWindow.count ((1146:ℕ):ℝ) ((2000:ℕ):ℝ) = 749 := by
  rw [← ZetaWindow.count_append (by norm_num : ((1146:ℕ):ℝ) ≤ ((1210:ℕ):ℝ))
    (by norm_num : ((1210:ℕ):ℝ) ≤ ((2000:ℕ):ℝ)),cnt54,cnt695]

#print axioms make_segment
#print axioms cnt749
end Psi094.EM
