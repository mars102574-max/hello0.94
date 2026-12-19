module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Mask
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Defs

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open Filter

abbrev barFilter : Filter ℝ := (Ultrafilter.of atTop : Ultrafilter ℝ)

lemma barFilter_le : barFilter ≤ atTop := Ultrafilter.of_le _

lemma barFilter_pos : ∀ᶠ t in barFilter, 0 < t :=
  (eventually_gt_atTop 0).filter_mono barFilter_le

namespace Sensors
open OAI.NumberTheory.Transcendence.Tensor

variable {R L A : Type} (S : Sensors R L)

def dummy (t : ℝ) : ℝ := ∑ i, (S.masks i).dummy t

variable [CommRing R] (V : View Plane L)

abbrev bose := V.maskBose S.masks S.z

variable [Finite L] [Field A] (P : Pricing R A)

def price (t : ℝ) : ℝ := P.maskPrice t V S.masks S.z

def bar : ℝ := limUnder barFilter (S.price V P)

end Sensors
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
