import Direct300.Schedule

namespace Direct300.S7760

def slice : Slice := ⟨26808654158, 26811953540, 90344221724, 90355865671, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206212 := by decide +kernel

def plan : Schedule 26808654158 26811953540 90344221724 90355865671 :=
  .leaf slice bounds.1

end Direct300.S7760
