module

public import OAI.NumberTheory.Transcendence.Tensor.Price
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy

open OAI.NumberTheory.Transcendence

open Tensor Schanuel.TensorPrice
open scoped Classical

section
variable {K E X : Type} [Field K]

abbrev lot [Finite X] (L : Layout E X) (x : X → K) : Obj K E := (Raw.of L x).obj

def Fits (p : Price K E) (x : Obj K E) (c : ℝ) : Prop := x ≠ 0 → p x ≤ c

abbrev wid (p : Price K E) (s : Finset E) : ℝ := p.width ((↑) : s → E)

end

abbrev legs {I S : Type} (D : I → Type) (a : I → S) :=
  Layout.pi fun i => Layout.atom (a i) (D i)

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy
