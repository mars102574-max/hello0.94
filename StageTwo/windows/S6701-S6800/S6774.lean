import Direct300.Schedule

namespace Direct300.S6774

def slice : Slice := ⟨23546113819, 23549432623, 78863287607, 78874931560, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 207426 := by decide +kernel

def plan : Schedule 23546113819 23549432623 78863287607 78874931560 :=
  .leaf slice bounds.1

end Direct300.S6774
