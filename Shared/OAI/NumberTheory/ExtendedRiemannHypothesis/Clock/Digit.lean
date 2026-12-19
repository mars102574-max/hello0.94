module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.DigitCircuit
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.FiniteRead
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Splitting
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Contract

import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Finish
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.JobTheorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Result

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open Primes

theorem digit [FiniteRead] (split : Fan.SplittingThm) (pulse : Resonance.PulseTheorem)
    {K : Type} [Field K] [NumberField K] (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (sa : ScaleParams) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    HasDigitCircuits Q sa H J := by
  obtain ⟨lo, seeds⟩ := pulse Q hq sa H J
  exact Upgrade.digit bits_thm (jobThm split) hq lo seeds

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
