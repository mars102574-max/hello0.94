module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Circuit

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open Birth NumberField

def Narrow {n : ℕ} {E R : Type} [Semiring R] (x : Sig n E (R × R)) (h : ℝ) : Prop :=
  ∀ i e, WidthLE (x i e).1 h ∧ WidthLE (x i e).2 h

def BranchNarrow {q n : ℕ} {p : Params q} {E R : Type} [Semiring R]
    (b : Branch p n E (R × R)) (h : ℝ) : Prop :=
  (∀ i, Narrow (b.x i) h) ∧ (∀ j, Narrow (b.y j) h)

abbrev Construction : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ C : ℝ, ∀ {q} (p : Params q), C ≤ p.B →
    ∀ {n} (S : State) (ctrl : S.E → Equiv.Perm (Fin n)) (Y : Sig n S.E (𝓞 K × 𝓞 K)),
      S.center.HoldsOn p.S ctrl → Held S.view p.Kin Y → Narrow Y (Real.log p.B) →
      ∃ (T : State) (f : Hom S T), Born f (n / p.B ^ 120 : ℝ) ∧
        ∃ s : Setup p T.view n (𝓞 K × 𝓞 K),
          s.ctrl = ctrl ∘ f ∧ s.Y = (fun i => Y i ∘ f) ∧
          ∃ g : Fork p n T.E (𝓞 K × 𝓞 K), g.Final s ∧
            Narrow (g.raw s.ctrl p.k) (p.k * Real.log p.B ^ 4) ∧
            BranchNarrow g.fst (p.k * Real.log p.B ^ 4) ∧
            BranchNarrow g.snd (p.k * Real.log p.B ^ 4)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
