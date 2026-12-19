import Direct300.Schedule

namespace Direct300.S7455

def slice : Slice := ⟨25801475499, 25804780589, 86792817155, 86804461104, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206569 := by decide +kernel

def plan : Schedule 25801475499 25804780589 86792817155 86804461104 :=
  .leaf slice bounds.1

end Direct300.S7455
