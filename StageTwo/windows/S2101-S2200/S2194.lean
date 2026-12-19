import Direct300.Schedule

namespace Direct300.S2194

def slice : Slice := ⟨8033467359, 8036956652, 25531691662, 25543336671, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218081 := by decide +kernel

def plan : Schedule 8033467359 8036956652 25531691662 25543336671 :=
  .leaf slice bounds.1

end Direct300.S2194
