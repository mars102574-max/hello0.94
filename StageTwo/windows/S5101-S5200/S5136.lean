import Direct300.Schedule

namespace Direct300.S5136

def slice : Slice := ⟨18078569969, 18081929032, 59790498483, 59802142433, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209942 := by decide +kernel

def plan : Schedule 18078569969 18081929032 59790498483 59802142433 :=
  .leaf slice bounds.1

end Direct300.S5136
