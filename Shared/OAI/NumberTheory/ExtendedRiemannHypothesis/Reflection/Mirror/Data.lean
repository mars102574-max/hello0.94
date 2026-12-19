module

public import OAI.NumberTheory.Transcendence.Tensor.Price

@[expose] public section

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

structure MirrorData (T : ℝ) (K₀ K₁ S : Finset Plane) : Prop where
  one_le : 1 ≤ T
  origin : 0 ∈ K₀
  subset : K₀ ⊆ K₁
  upper : ∀ x ∈ K₀, 0 ≤ x 1
  zero_cone : ∀ P : Plane, 0 < P 0 → P 1 ≤ -P 0 → ∀ x ∈ K₀, ⟪P,x⟫ ≤ 0
  same_support : ∀ P : Plane, 0 < P 0 → -T * P 0 ≤ P 1 → ∀ x ∈ K₁, ∃ y ∈ K₀, ⟪P,x⟫ ≤ ⟪P,y⟫
  shared : 0 ∈ S
  lower : ∀ x ∈ S, x 1 ≤ 0
  axis : ∃ a b : ℝ, a ≤ -T ∧ T ≤ b ∧ !₂[a,0] ∈ S ∧ !₂[b,0] ∈ S ∧
    ∀ x ∈ K₀, x 0 ∈ Set.Icc a b

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
