import OAI.NumberTheory.ExtendedRiemannHypothesis.Rational
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.CriticalLine
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Theorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Exists
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Theorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.UnboundedGain
import OAI.NumberTheory.ExtendedRiemannHypothesis.LFunction.CriticalStrip

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField IsDedekindDomain
open scoped Classical

theorem dedekindZeta_criticalLine :
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
      (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2) :=
  critical_line_of_comparison Primes.primeTarget hasDigitPrimes arithmeticBound gainLowerBound

theorem riemannHypothesis : _root_.RiemannHypothesis :=
  CriticalLine.riemannHypothesis dedekindZeta_criticalLine

theorem exists_heckeLFunction :
  ∀ (K : Type) [Field K] [NumberField K] (χ : HeckeCharacter K),
    ∃ D, HasHeckeEulerFactors χ D ∧ ∀ S, ∃ L, IsLFunction D S L ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → AnalyticAt ℂ L s) ∧ RegularOffCriticalLine L :=
  heckeCriticalStrip_of_criticalLine dedekindZeta_criticalLine

theorem exists_artinLFunction :
  ∀ (K F : Type) [Field K] [Field F] [NumberField K] [NumberField F]
    [Algebra K F] [IsGalois K F]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ Gal(F/K) V),
    ∃ D, HasArtinEulerFactors ρ D ∧ ∀ S, ∃ L, IsLFunction D S L ∧
      RegularOffCriticalLine L :=
  artinCriticalStrip_of_criticalLine dedekindZeta_criticalLine

end OAI.NumberTheory.ExtendedRiemannHypothesis
