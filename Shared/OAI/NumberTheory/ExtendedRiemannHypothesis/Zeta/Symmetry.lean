module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.DedekindZeta

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

def ReflectsZeros (g : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → g (1 - s) = 0

def ExistsContinuation : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ g, IsContinuation K g ∧ ReflectsZeros g

end OAI.NumberTheory.ExtendedRiemannHypothesis
