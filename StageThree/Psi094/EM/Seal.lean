import Psi094.EM.EndToEnd
import Psi094.Stream.Charge

/-! Each new sign bracket yields one zero, and an upper bound on the
total count excludes all omissions as well as excess multiplicities. -/
namespace Psi094.EM
open Buthe Buthe.StageTwo Buthe.Opt.OneShotZeroBracket
open Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage2ClosedWindowDemo
open Psi094.Midpoint
set_option autoImplicit false
set_option maxHeartbeats 500000

theorem sealSegment {l u k n : Nat} {xs : List (Nat × Nat)}
    (h : l ≤ u) (hg : geom l u k xs = true) (hz : ∀ q ∈ xs, HasRoot q)
    (hc : ZetaWindow.count (l:ℝ) (u:ℝ) ≤ n) (hn : xs.length = n) :
    Segment ((k:ℝ)/unit20) l u (xs.map (wideBoxOfRat unit20)) ∧
    ZetaWindow.count (l:ℝ) (u:ℝ) = n := by
  have hh : checkOneShotGeomAux (l*unit20) (u*unit20) xs = true :=
    (Bool.and_eq_true _ _ |>.mp hg).1
  have hv := validWideZeroList_of_oneShot (lo:=l) (hi:=u) (den:=unit20)
    (by decide) hh hz (hc.trans_eq hn.symm)
  have hn' := count_eq_length_of_validWideZeroList_simple hv (by
    intro b hb
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hb
    rfl)
  rw [List.length_map,hn] at hn'
  exact ⟨make_segment h hg hz hn' hn,hn'⟩

theorem join2000 {u : ℕ} {xs : List ZeroBox} (h : Segment (2/1048576) 2000 u xs) :
    ValidWideZeroList 0 u (list2000 ++ xs) ∧
    ∀ b ∈ list2000 ++ xs, Fine (2/1048576) b := by
  rw [list2000,List.append_assoc]
  exact complete (by norm_num) (segment749.append h)

#print axioms sealSegment
#print axioms join2000
end Psi094.EM
