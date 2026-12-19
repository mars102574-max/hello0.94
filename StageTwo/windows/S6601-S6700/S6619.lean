import Direct300.Schedule

namespace Direct300.S6619

def slice : Slice := ⟨23031440636, 23034762770, 77058475449, 77070119401, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207634 := by decide +kernel

def plan : Schedule 23031440636 23034762770 77058475449 77070119401 :=
  .leaf slice bounds.1

end Direct300.S6619
