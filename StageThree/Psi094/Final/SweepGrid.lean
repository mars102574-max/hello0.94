import Psi094.Final.Stream

/-! Check half-open index ranges. The recursion splits at the midpoint,
so no list of all the indices is constructed. Exhausted fuel fails closed. -/
namespace Psi094.Final.Eval
open Buthe
set_option autoImplicit false
set_option maxHeartbeats 1200000

structure Job where
  band : Band
  lattice : Lattice
  sums : Source

def job (w : Band) (q : Lattice) (pre : List ZeroBox)
    {rs : Psi094.Shard.Data} (tree : Direct300.Pages rs) : Job :=
  ⟨w, q, source w.H pre tree⟩

def Job.test (j : Job) (i : ℕ) : Bool := j.sums.cell j.band j.lattice i

def Job.scan (j : Job) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k+1, l, u =>
    if l+1 = u then j.test l
    else if l+1 < u then
      let m := (l+u)/2
      j.scan k l m && j.scan k m u
    else false

def Job.check (j : Job) (l u : ℕ) : Bool :=
  j.scan ((u-l).log2 + 2) l u

def Job.Span (j : Job) (l u : ℕ) : Prop :=
  ∀ i : ℕ, l ≤ i → i < u → j.test i = true

def Job.Passed (j : Job) : Prop := j.Span 0 j.lattice.cells

variable {j : Job} {a b c k : ℕ}

theorem Job.Span.join (l : j.Span a b) (r : j.Span b c) : j.Span a c := by
  intro i hl hu
  exact (lt_or_ge i b).elim (l i hl) (fun h => r i h hu)

theorem Job.scan_sound (ok : j.scan k a b = true) : j.Span a b := by
  induction k generalizing a b with
  | zero => simp [Job.scan] at ok
  | succ k ih =>
    rw [Job.scan] at ok
    split at ok
    · intro i hl hu
      have he : i = a := by omega
      exact he.symm ▸ ok
    · split at ok
      · simp only [Bool.and_eq_true] at ok
        exact (ih ok.1).join (ih ok.2)
      · contradiction

theorem Job.checked (ok : j.check a b = true) : j.Span a b := Job.scan_sound ok

theorem Job.passed (h : j.Span 0 j.lattice.cells) : j.Passed := h

theorem cells_of_job (w : Band) (q : Lattice) (pre : List ZeroBox)
    {rs : Psi094.Shard.Data} (tree : Direct300.Pages rs)
    (h : (job w q pre tree).Passed) : w.Cells q (table pre rs) := by
  intro i hi
  have ht := h i (Nat.zero_le _) hi
  change (source w.H pre tree).cell w q i = true at ht
  rw [source_eq,cell_eq] at ht
  exact ht

end Psi094.Final.Eval
