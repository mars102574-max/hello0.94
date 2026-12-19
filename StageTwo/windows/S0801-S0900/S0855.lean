import Direct300.Schedule

namespace Direct300.S0855

def slice : Slice := ⟨3275830285, 3279471374, 9943444533, 9955076502, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 227569 := by decide +kernel

def plan : Schedule 3275830285 3279471374 9943444533 9955076502 :=
  .leaf slice bounds.1

end Direct300.S0855
