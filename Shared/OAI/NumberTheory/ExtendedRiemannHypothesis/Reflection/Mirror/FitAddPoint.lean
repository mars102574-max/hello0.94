module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Pages

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

def AddPoint : Prop :=
  ∀ {K : Type} [Field K], (¬ NumberField K) →
  ∀ {S : Finset Plane}, Controls S →
    ∀ p : Price K Plane, p.d = dist →
      ∀ M : ℝ,
        (∀ x y : Obj K Plane, x ≠ 0 → y ≠ 0 → ∀ a b : ℕ,
          (Obj.map some y *
            (Raw.label K (Option.map (Subtype.val : S → Plane)) (Fin 2)).obj ^ a *
            (Raw.edge K none (some tip) (Fin 2)).obj ^ b).Res (Obj.map some x) →
          p x ≤ p y + a * wid p S + b * M) →
        ∃ q : Price K (Option Plane),
          q.pull some = p ∧
          wid q (insert none (S.image some)) ≤ wid p S ∧
          q.d none (some tip) ≤ M

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
