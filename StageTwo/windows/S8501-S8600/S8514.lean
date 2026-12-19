import Direct300.Schedule

namespace Direct300.S8514

def slice : Slice := ⟨29291364285, 29294650543, 99123759575, 99135403527, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205392 := by decide +kernel

def plan : Schedule 29291364285 29294650543 99123759575 99135403527 :=
  .leaf slice bounds.1

end Direct300.S8514
