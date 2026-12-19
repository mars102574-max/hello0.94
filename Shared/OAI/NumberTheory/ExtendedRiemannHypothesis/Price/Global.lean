module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.ProductFormula
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Descent
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Close
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Close

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

public theorem Price.localProductFormula : Price.LocalProductFormula :=
  Envelope.localProductFormula_of_height Price.Height.exists_price

public theorem ColdPrice.exists_pf (A : Type)
    [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] :
    ∃ H : ColdPrice A, H.ProductFormula :=
  Price.localProductFormula.global

end OAI.NumberTheory.ExtendedRiemannHypothesis
