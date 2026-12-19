import Direct300.Schedule

namespace Direct300.S5446

def slice : Slice := ⟨19118536153, 19121886613, 63400122799, 63411766749, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209404 := by decide +kernel

def plan : Schedule 19118536153 19121886613 63400122799 63411766749 :=
  .leaf slice bounds.1

end Direct300.S5446
