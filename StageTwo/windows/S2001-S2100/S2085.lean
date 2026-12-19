import Direct300.Schedule

namespace Direct300.S2085

def slice : Slice := ⟨7652693207, 7656190597, 24262385633, 24274030644, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 218587 := by decide +kernel

def plan : Schedule 7652693207 7656190597 24262385633 24274030644 :=
  .leaf slice bounds.1

end Direct300.S2085
