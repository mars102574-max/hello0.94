module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.AlgebraicClosure

namespace OAI.NumberTheory.Transcendence

public noncomputable abbrev qbar : IntermediateField ℚ ℂ :=
  algebraicClosure ℚ ℂ

public instance : IsAlgClosure ℚ qbar := algebraicClosure.isAlgClosure ℚ ℂ
public instance : IsAlgClosed qbar := IsAlgClosure.isAlgClosed ℚ

end OAI.NumberTheory.Transcendence
