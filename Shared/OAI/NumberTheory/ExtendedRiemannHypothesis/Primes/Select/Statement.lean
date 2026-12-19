module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Spec
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Statement

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Filter
open scoped ComplexConjugate

@[expose] public def Selects : Prop :=
  ∀ {G : Type} [Fintype G] {w : G → Nat.Primes → ℝ} {r : G → ℂ → ℂ} {d : ℕ},
    Gaussian.Explicit w r →
    (∀ g, r g 1 = 1 / (d : ℂ)) →
    (∀ g (z : ℂ), 1 / 2 < z.re → r g (conj z) = conj (r g z)) →
    (∀ x : ℝ, 1 / 2 < x → x < 1 → ∑ g, r g x = 0) →
    (∃ (g : G) (z : ℂ), 1 / 2 < z.re ∧ z.re < 1 ∧ r g z ≠ 0) →
    ∀ᶠ J : ℕ in atTop, ∀ q : ℕ, 1 < q →
      ∃ g c, 0 < c ∧ ∀ᶠ b : ℕ in atTop,
        let m := b ^ J
        ∃ H, RegularH b m c H ∧ Smoothed b m q H d (w g)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
