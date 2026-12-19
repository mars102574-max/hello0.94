module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Theorem
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Law
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Law

import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Paired
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Proof
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Envelope

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

public theorem phaseLaw : PhaseLaw :=
  @phaseLaw_of_paired Mask.law (@pairedLaw Mask.law)

public theorem envelope : EnvelopeLaw :=
  @envelopeLaw Mask.law phaseLaw

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
