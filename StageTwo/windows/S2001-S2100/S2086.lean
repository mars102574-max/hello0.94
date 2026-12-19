import Direct300.Schedule

namespace Direct300.S2086

def slice : Slice := ⟨7656190597, 7659687910, 24274030644, 24285675652, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 218583 := by decide +kernel

def plan : Schedule 7656190597 7659687910 24274030644 24285675652 :=
  .leaf slice bounds.1

end Direct300.S2086
