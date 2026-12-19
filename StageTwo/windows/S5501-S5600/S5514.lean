import Direct300.Schedule

namespace Direct300.S5514

def slice : Slice := ⟨19346306444, 19349655088, 64191911356, 64203555306, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209291 := by decide +kernel

def plan : Schedule 19346306444 19349655088 64191911356 64203555306 :=
  .leaf slice bounds.1

end Direct300.S5514
