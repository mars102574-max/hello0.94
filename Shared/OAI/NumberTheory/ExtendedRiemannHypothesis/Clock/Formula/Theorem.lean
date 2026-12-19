module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.API
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Template
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Assemble

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

public theorem formulaThm : FormulaThm :=
  Formula.of_template (@Window.hasTemplate)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
