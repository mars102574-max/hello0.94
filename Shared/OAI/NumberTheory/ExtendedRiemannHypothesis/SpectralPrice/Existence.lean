import OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice.Laws
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Convexity
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.Cost
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Entropy
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.FlatLaw
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Triangle
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.StrictComparison

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

attribute [local instance] priceHull labelCopyBound

theorem spectralPrice : SpectralPrice where
  canon := priceCorrespondence
  world := priceHull
  placements := placementRules
  flat := flatLaw_of_jointConvexity jointConvexity triangleWidthLaw
  copy := entropyCopyLaw
  joint := jointConvexity
  triangle := triangleWidthLaw
  cloning := labelCopyBound
  widthScale := widthScale
  spectral := spectralComparison

end OAI.NumberTheory.ExtendedRiemannHypothesis
