import Direct300.Schedule

namespace Direct300.S5513

def slice : Slice := ⟨19342957774, 19346306444, 64180267408, 64191911356, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209292 := by decide +kernel

def plan : Schedule 19342957774 19346306444 64180267408 64191911356 :=
  .leaf slice bounds.1

end Direct300.S5513
