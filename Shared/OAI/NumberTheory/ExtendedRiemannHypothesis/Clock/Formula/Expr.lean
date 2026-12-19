module

public import Mathlib.Data.Matrix.Basis

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

inductive Expr (C L : Type)
  | diag (z : ℤ) (keep : C → Bool)
  | block (i j : C) (l : L)
  | add (f g : Expr C L)
  | mul (f g : Expr C L)

namespace Expr

variable {C L : Type}

def eval {R : Type*} [Ring R] [Fintype C] [DecidableEq C]
    (T : L → Matrix C C R) : Expr C L → Matrix C C R
  | diag z keep => Matrix.diagonal fun i => if keep i then z else 0
  | block i j l => Matrix.single i j (T l i j)
  | add f g => f.eval T + g.eval T
  | mul f g => f.eval T * g.eval T

def leaves : Expr C L → ℕ
  | diag .. => 0
  | block .. => 1
  | add f g => f.leaves + g.leaves
  | mul f g => f.leaves + g.leaves

def mass : Expr C L → ℕ
  | diag z _ => max 1 z.natAbs
  | block .. => 1
  | add f g => f.mass + g.mass
  | mul f g => f.mass * g.mass

theorem mass_pos (f : Expr C L) : 0 < f.mass := by
  induction f with
  | diag z _ => exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 z.natAbs)
  | block => exact Nat.zero_lt_one
  | add _ _ hf hg => exact Nat.add_pos_left hf _
  | mul _ _ hf hg => exact Nat.mul_pos hf hg

def deg (w : L → ℕ) : Expr C L → ℕ
  | diag .. => 0
  | block _ _ l => w l
  | add f g => max (f.deg w) (g.deg w)
  | mul f g => f.deg w + g.deg w

def Forces (P : C → C → L → Prop) : Expr C L → Prop
  | diag z _ => z = 0
  | block i j l => P i j l
  | add f g => f.Forces P ∧ g.Forces P
  | mul f g => f.Forces P ∨ g.Forces P

def Homogeneous (w : L → ℕ) : Expr C L → ℕ → Prop
  | diag z _, n => z = 0 ∨ n = 0
  | block _ _ l, n => w l = n
  | add f g, n => f.Homogeneous w n ∧ g.Homogeneous w n
  | mul f g, n => ∃ n₁ n₂, n₁ + n₂ = n ∧ f.Homogeneous w n₁ ∧ g.Homogeneous w n₂

theorem Homogeneous.eval_scale
    {R k : Type*} [Ring R] [CommSemiring k] [Algebra k R] [Fintype C] [DecidableEq C]
    {w : L → ℕ} {f : Expr C L} {n : ℕ} (h : f.Homogeneous w n)
    (T : L → Matrix C C R) (γ : k) :
    f.eval (fun l => γ ^ w l • T l) = γ ^ n • f.eval T := by
  induction f generalizing n with
  | diag z keep =>
    obtain rfl | rfl := h <;> simp [eval]
  | block i j l =>
    change w l = n at h
    simp [eval, h]
  | add _ _ hf hg =>
    rw [eval, eval, hf h.1, hg h.2, smul_add]
  | mul _ _ hf hg =>
    obtain ⟨_, _, rfl, h₁, h₂⟩ := h
    rw [eval, eval, hf h₁, hg h₂, smul_mul_smul_comm, pow_add]

end Expr

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
