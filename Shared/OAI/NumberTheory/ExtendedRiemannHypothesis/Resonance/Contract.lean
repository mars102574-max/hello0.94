module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.DigitCircuit
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Defs

@[expose] public section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open NumberField

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open Primes

def CanLowDigit {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)
    (sa : ScaleParams) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) : Prop :=
  ∃ C : ℕ, ∀ᶠ s in Scale.large Q.q sa,
    ∀ (d : Digit s) (F : Profile), d.low → ApertureProfile F →
      ∀ᶠ n in Filter.atTop,
        ∃ (E : Type) (_ : Finite E) (_ : Nonempty E)
          (ι : Type) (_ : Fintype ι)
          (V : View Plane E) (lows : ι → Low Q E) (o z : Fin n → E → 𝓞 K),
          FullDigit Q H J C d F V lows o z

def PulseTheorem : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (Q : DigitPrime K), 10^6 ≤ Q.q →
    ∀ (sa : ScaleParams) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)),
      CanLowDigit Q sa H J ∧ CanSeed Q sa H J

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
