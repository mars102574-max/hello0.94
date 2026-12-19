module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Basic
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Cell
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Holds
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Defs

@[expose] public section

open NumberField

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

open Birth

abbrev Binary (K : Type) [Field K] (Q : ℝ) (A B : Cell) : Prop :=
  ∀ (S : State) (U : Cell) (x : S.E → 𝓞 K) {h : ℝ}, 0 ≤ h → h ≤ Q ^ 4 →
    (∀ e, WidthLE (x e) h) → S.center.HoldsOn U x →
    Can S (1 / Q ^ 160) fun T g (y : T.E → 𝓞 K × 𝓞 K) =>
      (∀ e, (y e).1 + (y e).2 = x (g e)) ∧
      T.center.HoldsOn ↑(U ⊔ A) (fun e => (y e).1) ∧
      T.center.HoldsOn ↑(U ⊔ B) (fun e => (y e).2) ∧
      (∀ e, WidthLE (y e).1 (h + 1000 * Real.log Q)) ∧
      ∀ e, WidthLE (y e).2 (h + 1000 * Real.log Q)

structure Splitting (K : Type) [Field K] [NumberField K] (Q : ℝ) : Prop where
  split {n : ℕ} (f : Fan n) (hn : n ≤ Q) : ∃ wall : Bin n → Cell,
    (∀ i P, P ∉ f.inside i → Q * ‖P‖ ≤ (wall i).support P) ∧
    ∀ (S : State) (U : Cell) (x : S.E → 𝓞 K) {h : ℝ}, 0 ≤ h → h ≤ Q →
      (∀ e, WidthLE (x e) h) → S.center.HoldsOn U x →
      Can S (1 / Q) fun T g (y : T.E → Bin n → 𝓞 K) =>
        (∀ e, ∑ i, y e i = x (g e)) ∧
        (∀ i, T.center.HoldsOn ↑(U ⊔ wall i) (fun e => y e i)) ∧
        ∀ e i, WidthLE (y e i) (h + 10000 * Real.log Q ^ 2)
  gap : Binary K Q
    (Cell.seg !₂[3 * Q ^ 10, -(Q ^ 210)])
    (Cell.seg !₂[3 * Q ^ 10,   Q ^ 210])

abbrev SplittingThm : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ C : ℝ, ∀ Q ≥ C, Splitting K Q

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
