import Psi094.Shard.Sheet
import Psi094.EM.Combine

/-! From a list of disjoint brackets and two endpoint inequalities to the
complete set of zeros on (a,b], including the count with multiplicity.
No bound on the largest row width is assumed. -/
namespace Psi094.Shard
open Buthe Buthe.StageTwo Buthe.Opt.OneShotZeroBracket
open Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage2ClosedWindowDemo
open Psi094.EM (unit20)
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {a b n w l h : ℕ} {xs : Data}

theorem inside_check (u v : ℕ) (ys : Data) :
    inside u v ys = checkOneShotGeomAux u v ys := by
  induction ys generalizing u with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨i,j⟩
    rw [inside,checkOneShotGeomAux,ih]

def Sealed (a b n : ℕ) (xs : Data) : Prop :=
  ValidWideZeroList a b (xs.map (wideBoxOfRat unit20)) ∧
  ZetaWindow.count (a:ℝ) (b:ℝ) = n

theorem Sheet.seal (s : Sheet a b n w xs) (left : l ≤ ZetaWindow.count 0 (a:ℝ))
    (right : ZetaWindow.count 0 (b:ℝ) ≤ h) (enough : h ≤ l+n) :
    Sealed a b n xs := by
  have geom : checkOneShotGeomAux (a*unit20) (b*unit20) xs = true :=
    (inside_check _ _ _).symm.trans s.separated
  have ha : (0:ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (a:ℝ) ≤ b := by exact_mod_cast s.order
  have total := ZetaWindow.count_append ha hb
  have upper : ZetaWindow.count (a:ℝ) (b:ℝ) ≤ n := by omega
  have valid := validWideZeroList_of_oneShot (lo:=a) (hi:=b) (den:=unit20)
    (by decide) geom s.roots (upper.trans_eq s.count.symm)
  have eq := count_eq_length_of_validWideZeroList_simple valid (by
    intro x hx
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    rfl)
  rw [List.length_map,s.count] at eq
  exact ⟨valid,eq⟩

theorem Sealed.extend (s : Sealed a b n xs) (hab : a ≤ b)
    (left : ZetaWindow.count 0 (a:ℝ) = l) :
    ZetaWindow.count 0 (b:ℝ) = l+n := by
  rw [← ZetaWindow.count_append (Nat.cast_nonneg a : (0:ℝ) ≤ a)
    (by exact_mod_cast hab : (a:ℝ) ≤ b),left,s.2]

#print axioms Sheet.seal
#print axioms Sealed.extend
end Psi094.Shard
