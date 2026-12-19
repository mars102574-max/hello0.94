import Psi094.EM.Bracket

/-! Interface for workers. The claims are invariant under reassociation of
the windows. The precise count of zeros with multiplicity comes later. -/
namespace Psi094.Shard
set_option autoImplicit false
set_option maxRecDepth 262144
set_option maxHeartbeats 1300000

abbrev Data := List (ℕ × ℕ)
def inside : ℕ → ℕ → Data → Bool
  | _, _, [] => true
  | u, v, (a,b)::rest =>
    Nat.blt u a && Nat.blt a b && Nat.ble b v && inside b v rest

def span (xs : Data) := (xs.map fun p => p.2 - p.1).sum

structure Sheet (lo hi n w : ℕ) (xs : Data) : Prop where
  order : lo ≤ hi
  separated : inside (lo*2^20) (hi*2^20) xs = true
  roots : ∀ x ∈ xs, EM.HasRoot x
  count : xs.length = n
  width : span xs = w

variable {a b c u v w n m r s : ℕ} {xs ys : Data}

theorem inside_append (hu : u ≤ v) (hv : v ≤ w)
    (h : inside u v xs = true) (g : inside v w ys = true) :
    inside u w (xs ++ ys) = true := by
  induction xs generalizing u with
  | nil =>
    cases ys with
    | nil => rfl
    | cons t ts =>
      rcases t with ⟨l,k⟩
      simp only [List.nil_append,inside,Bool.and_eq_true,Nat.blt_eq] at g ⊢
      exact ⟨⟨⟨hu.trans_lt g.1.1.1,g.1.1.2⟩,g.1.2⟩,g.2⟩
  | cons t ts ih =>
    rcases t with ⟨l,k⟩
    simp only [List.cons_append,inside,Bool.and_eq_true,Nat.ble_eq] at h ⊢
    exact ⟨⟨h.1.1,h.1.2.trans hv⟩,ih h.1.2 h.2⟩

theorem Sheet.append (p : Sheet a b n r xs) (q : Sheet b c m s ys) :
    Sheet a c (n+m) (r+s) (xs++ys) := by
  refine ⟨p.order.trans q.order,
    inside_append (Nat.mul_le_mul_right _ p.order) (Nat.mul_le_mul_right _ q.order)
      p.separated q.separated, ?_, ?_, ?_⟩
  · intro t ht
    exact (List.mem_append.mp ht).elim (p.roots t) (q.roots t)
  · rw [List.length_append,p.count,q.count]
  · rw [← p.width,← q.width]
    simp only [span,List.map_append,List.sum_append]

#print axioms Sheet.append
end Psi094.Shard
