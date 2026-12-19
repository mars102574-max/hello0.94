import Psi094.Bezier.Kernel
import Psi094.Interp.Sharp

/-! Integer to real control values. Each row sums to D. The absolute
row sums are less than 1.566 D, so sample errors are not excessive. -/
namespace Psi094.Bezier
open Finset
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 65536

def atom (a : List (ℕ × ℕ)) (j : ℕ) : ℤ :=
  let p := a[j]?.getD (0,0)
  (p.1:ℤ) - p.2

def entry (i j : ℕ) := atom (matrix i) j

theorem row_test : ∀ i : Fin 8, (matrix i.val).length = 8 ∧
    ((List.range 8).map (entry i.val)).sum = (D:ℤ) ∧
    ((List.range 8).map fun j => (entry i.val j).natAbs).sum ≤ 828576 := by decide +kernel

theorem spec {i : ℕ} (hi : i ∈ range 8) :
    (matrix i).length = 8 ∧
    (∑ j ∈ range 8, (entry i j:ℝ)) = (D:ℝ) ∧
    (∑ j ∈ range 8, |(entry i j:ℝ)|) ≤ 828576 := by
  obtain ⟨h1,h2,h3⟩ := row_test ⟨i,mem_range.mp hi⟩
  dsimp only at h1 h2 h3
  have h2' := congrArg (fun z : ℤ => (z:ℝ)) h2
  have h3' : ((((List.range 8).map fun j => (entry i j).natAbs).sum:ℕ):ℝ) ≤ 828576 := by
    exact_mod_cast h3
  rw [← List.sum_toFinset (entry i) (List.nodup_range (n:=8)),List.toFinset_range] at h2'
  rw [← List.sum_toFinset (fun j => (entry i j).natAbs) (List.nodup_range (n:=8)),
    List.toFinset_range] at h3'
  refine ⟨h1,?_,?_⟩
  · simpa only [Int.cast_sum,Int.cast_natCast] using h2'
  · simpa using h3'

theorem dot_value (w k : ℕ) (as : List (ℕ × ℕ)) :
    ((dot w k as).1:ℝ) - (dot w k as).2 =
      ∑ j ∈ range as.length, (atom as j:ℝ)*sample w (k+j) := by
  induction as generalizing k with
  | nil => simp [dot]
  | cons p ps ih =>
    rw [List.length_cons,sum_range_succ']
    have ht (j : ℕ) : atom (p::ps) (j+1) = atom ps j := by simp [atom]
    have hs : (∑ j ∈ range ps.length, (atom (p::ps) (j+1):ℝ)*sample w (k+(j+1))) =
        ((dot w (k+1) ps).1:ℝ) - (dot w (k+1) ps).2 := by
      rw [ih]
      exact Finset.sum_congr rfl (fun j _ => by rw [ht,show k+(j+1) = k+1+j by omega])
    rw [hs,dot]
    simp only [Buthe.StageTwo.Opt.OSBridge.nat_add_eq,Buthe.StageTwo.Opt.OSBridge.nat_mul_eq,add_zero,
      show atom (p::ps) 0 = (p.1:ℤ)-p.2 by simp [atom]]
    push_cast
    ring

#print axioms spec
#print axioms dot_value
end Psi094.Bezier
