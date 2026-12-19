module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Mask
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Read

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice

open OAI.NumberTheory.Transcendence.Tensor

variable {K E G : Type} [Field K] [AddCommGroup G] [Finite G]
variable (p : ColdPrice K)

def readCost [Finite E] (V : View Plane E) (x : E → G) (f : Profile) : ℝ :=
  sInf {r | ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι) (s : ι → Finset Plane),
    Profile.mask s = f ∧ p.maskCost V x s = r}

def Valid (V : View Plane E) (x : E → G) (f : Profile) : Prop :=
  ∀ ⦃E' : Type⦄ [Finite E'] [Nonempty E'] (W : View Plane E') (j : E' → E),
    V.comap j ≤ W.center →
      p.readCost W (x ∘ j) f = 0

end OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
