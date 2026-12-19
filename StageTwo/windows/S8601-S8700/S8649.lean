import Direct300.Schedule

namespace Direct300.S8649

def slice : Slice := ⟨29734860131, 29738144172, 100695692746, 100707336696, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205253 := by decide +kernel

def plan : Schedule 29734860131 29738144172 100695692746 100707336696 :=
  .leaf slice bounds.1

end Direct300.S8649
