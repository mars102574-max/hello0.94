module

public import OAI.NumberTheory.Transcendence.Arith.Local.Defs

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Prime.PIT

open Filter Topology Local

def CyclicChebotarev : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (q : GQ →* G)
    (_ : IsLocallyConstant q)
    (Q : GQ → Prop)
    (_ : ∀ σ τ, Q (τ * σ * τ⁻¹) ↔ Q σ)
    (_ : ∀ σ τ (m n : ℕ), q σ = q τ ^ m → q τ = q σ ^ n → (Q σ ↔ Q τ))
    (P : Nat.Primes → Prop),
    (∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : qbar →+* Qpbar p) (g : GQp p),
      IsGeoFrob g p.val → (P p ↔ Q (resQ ι g))) →
    Tendsto (fun n : ℕ =>
      ({p : Nat.Primes | p.val ≤ n ∧ P p}.ncard : ℝ) /
      {p : Nat.Primes | p.val ≤ n}.ncard)
      atTop (𝓝 ((q '' {σ | Q σ}).ncard / ((Set.range q).ncard : ℝ)))

end OAI.NumberTheory.Transcendence.Arith.Prime.PIT
