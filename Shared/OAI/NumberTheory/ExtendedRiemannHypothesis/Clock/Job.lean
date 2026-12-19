module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Pitch
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.API
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Holds
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Defs

@[expose] public section
noncomputable section
open NumberField OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

variable {K : Type} [Field K]

structure Job (p : Params) (γ : 𝓞 K) (E : Type) extends Pitch p where
  y : E → 𝓞 K
  bit : E → 𝓞 K
  pad : Fin p.B → E → 𝓞 K
  bit_idem : ∀ e, bit e * bit e = bit e

namespace Job

variable {p : Params} {γ : 𝓞 K} {E E' : Type} (j : Job p γ E)

def low (i : Fin p.B) (e : E) : 𝓞 K := γ * j.bit e + j.pad i e

def letter : Letter p.B → (E → 𝓞 K)
  | .bit => j.bit
  | .low i => j.low i
  | .pad i => j.pad i

def Held (T : View Plane E) : Prop :=
  T.center.HoldsOn j.Uy j.y ∧ ∀ l, T.center.HoldsOn j.Ux (j.letter l)

def Small (η : ℝ) : Prop :=
  (∀ e, WidthLE (j.y e) p.B) ∧
    ∀ (l : Letter p.B) e, WidthLE (j.letter l e) ((p.B : ℝ) ^ 3 + l.cost * η)

def widthGoal (p : Params) (η : ℝ) : ℝ :=
  ((p.d : ℝ) - p.m) * η + p.m * (p.B : ℝ) ^ 200

def comap (f : E' → E) : Job p γ E' where
  toPitch := j.toPitch
  y := j.y ∘ f
  bit := j.bit ∘ f
  pad i := j.pad i ∘ f
  bit_idem _ := j.bit_idem _

@[simp]
theorem comap_letter (f : E' → E) (l : Letter p.B) :
    (j.comap f).letter l = j.letter l ∘ f := by
  cases l <;> rfl

variable {j} {η : ℝ} {T : View Plane E} {T' : View Plane E'}

theorem Small.comap (hj : j.Small η) (f : E' → E) : (j.comap f).Small η := by
  refine ⟨fun e => hj.1 _, fun l e => ?_⟩
  rw [comap_letter]
  exact hj.2 _ _

theorem Held.comap (hj : j.Held T) (f : E' → E) (hf : T.center.comap f ≤ T'.center) :
    (j.comap f).Held T' := by
  refine ⟨hj.1.pull hf, fun l => ?_⟩
  rw [comap_letter]
  exact (hj.2 l).pull hf

end Job

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
