module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.VTag
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Local
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Frob
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real NumberField Primes OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith

variable {K L : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}

def Eligible (s : Scale q P) (g : Gal(K/ℚ)) (V : View Plane L)
    (S : Sensors (𝓞 K) L) (z : L → 𝓞 K) : Prop :=
  ∀ T : Sensors (𝓞 K) L, (∀ ⦃w t⦄, S.Has w t → T.Has w t) →
    ∃ ρ > 0, ∀ v : FinPlace K, IsFrob v g → s.m < v.resPrime.val →
      ∀ x > (0 : ℝ), x * v.resPrime.val ∈ s.core.carrier →
        ((T.map v.toWhole).bose V).VTag v.resPrime.val s.m (v.toWhole ∘ z)
          (fun f => ∀ y : Plane, 0 < y 0 → |log (y 0) - log x| ≤ ρ → 3 / 4 * y 0 ≤ f y)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
