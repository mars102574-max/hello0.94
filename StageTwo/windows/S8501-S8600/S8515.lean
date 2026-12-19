import Direct300.Schedule

namespace Direct300.S8515

def slice : Slice := ⟨29294650543, 29297936784, 99135403527, 99147047475, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205391 := by decide +kernel

def plan : Schedule 29294650543 29297936784 99135403527 99147047475 :=
  .leaf slice bounds.1

end Direct300.S8515
