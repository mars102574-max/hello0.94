module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Data
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Cost
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Defs

@[expose] public noncomputable section

open Filter
open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

def permuted {q n : ℕ} (p : (Fin n → ZMod q) × Equiv.Perm (Fin n)) : Fin n → ZMod q :=
  p.1 ∘ p.2.symm

def baseView (q n : ℕ) (S K₁ : Finset Plane) :
    View Plane ((Fin n → ZMod q) × Equiv.Perm (Fin n)) :=
  View.copies K₁ Prod.fst ⊔ View.copies S Prod.snd

def MirrorBound : Prop :=
  ∀ {q : ℕ} [Fact q.Prime] (J : PlanePrice (trivAV (ZMod q)))
    {T : ℝ} {K₀ K₁ S : Finset Plane}, MirrorData T K₀ K₁ S →
    ∀ᶠ (n : ℕ) in atTop,
      n * (Real.log q *
        ((∫ P in {P : Plane | 0 < P 0 ∧ P 0 < P 1}, (P 1 - P 0) ∂angular) - 5 / T)) ≤
      J.center (baseView q n S K₁ ⊔ View.copy !₂[-1,1] permuted) - J.center (baseView q n S K₁)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
