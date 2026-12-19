module

public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Basic

@[expose] public section

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

abbrev Pages (S : Finset Plane) := Plane ⊕ {x : Plane // x ∉ S}

def page1 (S : Finset Plane) (x : Plane) : Pages S := .inl x

def page2 (S : Finset Plane) (x : Plane) : Pages S :=
  if h : x ∈ S then .inl x else .inr ⟨x, h⟩

def foldPages {S : Finset Plane} : Pages S → Plane := Sum.elim id Subtype.val

variable {S : Finset Plane} {x : Plane}

lemma page_eq (hx : x ∈ S) : page1 S x = page2 S x := by simp [page1, page2, hx]

lemma page2_of_notMem (hx : x ∉ S) : page2 S x = .inr ⟨x, hx⟩ := by simp [page2, hx]

@[simp] lemma fold_page1 : foldPages (page1 S x) = x := rfl

@[simp] lemma fold_page2 : foldPages (page2 S x) = x := by
  unfold page2; split <;> rfl

def tip : Plane := !₂[0,1]

@[simp] lemma tip_zero : tip 0 = 0 := by simp [tip]

@[simp] lemma tip_one : tip 1 = 1 := by simp [tip]

@[simp] lemma norm_tip : ‖tip‖ = 1 := by
  simp [tip, EuclideanSpace.norm_eq, Fin.sum_univ_two]

structure Controls (S : Finset Plane) : Prop where
  origin : 0 ∈ S
  lower : ∀ x ∈ S, x 1 ≤ 0
  nontrivial : (S : Set Plane).Nontrivial

lemma Controls.tip_notMem (h : Controls S) : tip ∉ S := by
  intro ht; have := h.lower _ ht; norm_num at this

def wid {K X : Type} [Field K] (p : Price K X) (A : Finset X) :=
  p.width (fun i : A => i.val)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
