module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.PriceLaws
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Patch
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.CopyLaw
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Space
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Placement
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Comparison
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Normalization

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

class SpectralPrice : Prop where
  canon : PriceCorrespondence
  world : PriceHull
  placements : Placements
  flat : FlatLaw
  copy : CopyLaw
  joint : JointConvexity
  triangle : TriangleWidthLaw
  cloning : LabelCopyBound
  widthScale : WidthScale
  spectral : Spectral

namespace SpectralPrice

attribute [scoped instance] canon world placements cloning widthScale spectral

end SpectralPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis
