module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Pages

@[expose] public section

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity

variable {K : Type} [Field K]

def controlled (S : Finset Plane) {m d : Type} [Fintype m] [Finite d]
    (v : m → d → K) : Obj K Plane :=
  (Raw.of ((Layout.shared (Subtype.val : S → Plane) m).prod (Layout.atom tip d))
    (fun z => ∑ c, if z.1 = (fun _ => c) then v c z.2 else 0)).obj

def ControlledVectors : Prop :=
  ∀ {K : Type} [Field K], ¬ NumberField K →
  ∀ {S : Finset Plane}, Controls S →
  ∀ p : Price K Plane, p.d = dist →
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
  ∃ (m d : Type) (_ : Fintype m) (_ : Fintype d)
    (_ : Nonempty m) (_ : Nonempty d) (_ : N ≤ Fintype.card d) (v : m → d → K),
    controlled S v ≠ 0 ∧ wid p S * bits m + (1 - ε) * bits d ≤ p (controlled S v)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity
