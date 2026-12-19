module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Expansion

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

variable {S K X : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    (p : Price W v) [Finite X]

def cost (V : View S X) (T : X → K) : WithBot ℝ :=
  p.val V.layout (V.expand T)

def center [Zero S] (V : View S X) : ℝ :=
  (p.cost V.center 1).unbotD 0

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
