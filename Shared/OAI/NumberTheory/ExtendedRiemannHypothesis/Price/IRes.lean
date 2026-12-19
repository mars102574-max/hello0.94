module

public import Mathlib.Algebra.Ring.Subring.Basic
public import OAI.NumberTheory.Transcendence.Tensor.Layout

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

def IRes {K S X Y : Type} [CommRing K] (R : Subring K)
    (L : Layout S X) (T : X → K) (M : Layout S Y) (U : Y → K) : Prop :=
  ∃ f : X × Y → R, (L.prod M).Pure f ∧ ∀ y, U y = ∑ᶠ x, T x * f (x, y)

end OAI.NumberTheory.Transcendence.Tensor.Layout
