import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Contract
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Integration.Digits
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Construct.Pulse
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Low
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Probe
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Transfer
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.Proof
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Localize
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Theorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Main
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Main
import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.CostBounds
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Theorem

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open Reflection.Mirror

theorem pulse : PulseTheorem := by
  intro K _ _ Q hq sa H J
  have reads : FiniteRead := finiteRead
  have masks : Mask.Law := Mask.law
  have hc : Construction := construct Fan.splitting
  have hs : PulseSaturation :=
    pulseSaturation probePropagation depthTransfer Probes.rulebook
  obtain ⟨low, high⟩ := digits mirrorBound hc lowPropagation hs Q hq sa H J
  exact ⟨low, high.toCanSeed Fan.splitting⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
