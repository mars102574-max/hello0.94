module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params
public import OAI.NumberTheory.Transcendence.Tensor.Price

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open OAI.NumberTheory.Transcendence.Tensor (Plane)

structure PeelGeom (p : Params) (u : Plane → ℝ)
    {C : Type} (inside : C → Set Plane) (time : C → ℝ) (ends : Finset C)
    (h : Plane → ℝ) : Prop where
  nonneg (P) : 0 ≤ h P
  add (P Q) : h (P + Q) ≤ h P + h Q
  wall (P) : h P ≤ p.Z * ‖P‖
  letter (P) : h P ≤ u P
  read (i) : i ∈ ends → ∀ P ∈ inside i, P 0 ≤ h P
  slow (src dst) (fast : p.a ≤ time dst - time src) (P Q : Plane) :
    P ∈ inside src → P + Q ∈ inside dst → h (P + Q) ≤ max (u Q) (p.V * Q 0)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
