module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.Aperture
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.Gain
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Mask

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open MeasureTheory

structure ReadFrame where
  anchors : Finset Plane
  shares : Fin 3 → Finset Plane

namespace ReadFrame

variable (r : ReadFrame)

def cell : Cell := Cell.hull r.anchors

def F : Profile := Profile.mask r.shares

structure Good : Prop where
  aperture_profile : ApertureProfile r.F
  width : r.cell.width + apertureMass / 100 ≤ (r.cell ⊔ Cell.seg finalSite).width
  integral : apertureMass ≤
    (r.F ⊔ Profile.span r.anchors).mass - (Profile.span r.anchors).mass
  placement (P : Momentum) (hs : P.s = 1) :
    (∃ u ∈ r.anchors, ((3 / 4 : ℝ) : EReal) < P.coord u) ∨
    (∃ x ∈ aperturePlus, P = .of x ∧ x 0 = 1 ∧
      ∀ i, ∃ u ∈ r.shares i, ((3 / 4 : ℝ) : EReal) < P.coord u)

end ReadFrame
end OAI.NumberTheory.ExtendedRiemannHypothesis
