import Direct300.Schedule

namespace Direct300.S7727

def slice : Slice := ⟨26699764237, 26703064225, 89959971394, 89971615341, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206250 := by decide +kernel

def plan : Schedule 26699764237 26703064225 89959971394 89971615341 :=
  .leaf slice bounds.1

end Direct300.S7727
