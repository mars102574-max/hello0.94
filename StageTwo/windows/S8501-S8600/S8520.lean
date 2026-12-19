import Direct300.Schedule

namespace Direct300.S8520

def slice : Slice := ⟨29311081582, 29314367741, 99193623270, 99205267222, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205385 := by decide +kernel

def plan : Schedule 29311081582 29314367741 99193623270 99205267222 :=
  .leaf slice bounds.1

end Direct300.S8520
