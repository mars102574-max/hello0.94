module
public import OAI.NumberTheory.Transcendence.Tensor.Price
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor

def angular : Measure Plane :=
  (2 : ENNReal)⁻¹ • (volume : Measure Plane).toSphere.map Subtype.val

lemma angular_def :
    angular = (2 : ENNReal)⁻¹ • (volume : Measure Plane).toSphere.map Subtype.val := by
  unfold angular
  rfl

instance : IsFiniteMeasure angular :=
  Measure.smul_finite _ (by simp)

@[expose] def rayMeasure : Measure ℝ :=
  (volume.restrict (Set.Ioi 0)).withDensity (fun r => ENNReal.ofReal ((r ^ 2)⁻¹))

def radial : Measure Plane :=
  (angular.prod rayMeasure).map (fun x => x.2 • x.1)

lemma radial_def : radial = (angular.prod rayMeasure).map (fun x => x.2 • x.1) := by
  unfold radial
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis
