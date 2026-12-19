module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.JobTag
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.JobPeel
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Defs

@[expose] public section
open NumberField OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open Birth
variable {K : Type} [Field K] [NumberField K]

structure Job.Success {p : Params} {γ : 𝓞 K} {E : Type}
    (j : Job p γ E) (T : View Plane E) (η : ℝ) (r : E → 𝓞 K) : Prop where
  width (e : E) : WidthLE (r e) (Job.widthGoal p η)
  tag : j.Tag T r
  peel : j.Peel T r

variable (K)

def JobConclusion (p : Params) : Prop :=
  ∀ (γ : 𝓞 K) (η : ℝ), 0 ≤ η → η ≤ (p.B : ℝ) ^ 402 →
    ∀ (S : State) (j : Job p γ S.E), j.Held S.view → j.Small η →
      Can S p.tol (fun T f => (j.comap f).Success T.view η)

def JobThm : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ b : ℕ, ∀ p : Params,
    b ≤ p.B → JobConclusion K p

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
