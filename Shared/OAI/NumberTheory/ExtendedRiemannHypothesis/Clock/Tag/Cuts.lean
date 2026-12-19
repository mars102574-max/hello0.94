module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Defs
public import Mathlib.LinearAlgebra.Matrix.Module

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag

variable {k : Type} [Field k] {m : ℕ} {C : Type} [Fintype C]

structure Cuts (A : SpectralAlgebra k m) (cone : C → Set Momentum) where
  proj : C → Module.End k A
  sum_proj (x : A) : ∑ i, proj i x = x
  spec_proj (i : C) (r : ℕ) (x : A) :
    A.spec r (proj i x) ⊆ A.spec r x ∩ cone i

namespace Cuts

variable {A : SpectralAlgebra k m} {cone : C → Set Momentum} (D : Cuts A cone)

def cut (x : A) (i : C) : A := D.proj i x

def mat : A →ₙₐ[k] Matrix C C (Module.End k A) where
  toFun u := Matrix.of fun i _ ↦ D.proj i ∘ₗ LinearMap.mulLeft k u
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [add_mul]
  map_smul' := by intros; ext; simp
  map_mul' := by
    intro u v
    ext i j x
    simp only [Matrix.of_apply, Matrix.mul_apply, LinearMap.sum_apply,
      Module.End.mul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← map_sum, ← Finset.mul_sum, D.sum_proj, mul_assoc]

lemma mat_apply (u x : A) (i j : C) :
    D.mat u i j x = D.proj i (u * x) :=
  rfl

open scoped Matrix.Module in
lemma mat_smul_cut [DecidableEq C] (u x : A) :
    D.mat u • D.cut x = D.cut (u * x) := by
  funext i
  simp only [Matrix.Module.smul_apply, Module.End.smul_def, mat_apply, cut]
  rw [← map_sum, ← Finset.mul_sum, D.sum_proj]

end Cuts

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
