module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open ProbabilityTheory
open scoped RealInnerProductSpace Classical

noncomputable def W {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (S : Finset E) : ℝ :=
  if h : S.Nonempty then Real.sqrt (2 * Real.pi) *
    (∫ g, S.sup' h (fun x => ⟪g, x⟫) ∂stdGaussian E)
  else 0

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
