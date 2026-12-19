module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Pricing

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction

@[expose] public def IsReduction {A R k : Type} [Field A] [CommRing R] [Field k]
    (P : Pricing R A) (ρ : R →+* k) (J : ColdPrice k) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → R),
    J.val L (ρ ∘ T) ≤ P.price.val L (P.map ∘ T)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
