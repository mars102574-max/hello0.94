module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Frob
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Filter
open scoped Topology

structure Chebotarev (K : Type*) [Field K] [NumberField K] : Prop where
  band (g : Gal(K/ℚ)) (B : Band) {c : ℝ} :
    c < B.logLength / Module.finrank ℚ K →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), c ≤ B.weight s (primeWeight g)
  auxPrime :
    ∀ᶠ m : ℝ in atTop, ∃ p : Nat.Primes,
      m ^ 2 ≤ Real.log p.val ∧ Real.log p.val ≤ 2 * m ^ 2 ∧ Splits K p

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
