module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Complex
public import OAI.NumberTheory.Transcendence.Arith.Thesis.L

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence Arith NumberField

def HeckeNonvanishing : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (χ : CFT.Hecke K)
    (S : Finset (FinPlace K)) (s : ℂ),
    0 < s.re → s.re < 1 → s.re ≠ 1 / 2 → χ.L S s ≠ 0

def ArtinNonvanishing : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (ρ : Artin qbar (GK K))
    (S : Finset (FinPlace K)) (s : ℂ),
    0 < s.re → s.re < 1 → s.re ≠ 1 / 2 → ρ.complexL S s ≠ 0

end OAI.NumberTheory.ExtendedRiemannHypothesis
