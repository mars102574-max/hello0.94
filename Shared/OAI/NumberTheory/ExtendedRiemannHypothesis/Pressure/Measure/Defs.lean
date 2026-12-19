module

public import OAI.NumberTheory.Transcendence.Tensor.Price
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity

public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Real MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace BoseMeasure

@[expose] def kernel (t r : ℝ) : ℝ :=
  cosh (r / (2 * t)) / (8 * π * t ^ 3 * r * sinh (r / (2 * t)) ^ 3)

@[expose] def density (t : ℝ) (p : Plane) : ENNReal :=
  ∫⁻ z : ℝ, ENNReal.ofReal (kernel t (√(‖p‖ ^ 2 + z ^ 2)))

end BoseMeasure

def bose (t : ℝ) : Measure Plane :=
  if 0 < t then volume.withDensity (BoseMeasure.density t) else 0

theorem BoseMeasure.bose_def {t : ℝ} (ht : 0 < t) :
    bose t = volume.withDensity (BoseMeasure.density t) :=
  ite_eq_left ht

theorem bose_of_nonpos {t : ℝ} (ht : t ≤ 0) : bose t = 0 :=
  ite_eq_right ht.not_gt

end OAI.NumberTheory.ExtendedRiemannHypothesis
