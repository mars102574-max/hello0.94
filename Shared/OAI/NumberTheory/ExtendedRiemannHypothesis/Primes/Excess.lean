module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Frob

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

def Scale.Excess {K : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}
    (s : Scale q P) (h : Gal(K/ℚ)) : Prop :=
  BandExcess s.b s.m q s.H s.core (Module.finrank ℚ K) (primeWeight h⁻¹)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
