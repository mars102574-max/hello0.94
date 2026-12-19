import Direct300.Schedule

namespace Direct300.S4235

def slice : Slice := ⟨15039553466, 15042941460, 49299155905, 49310800913, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211750 := by decide +kernel

def plan : Schedule 15039553466 15042941460 49299155905 49310800913 :=
  .leaf slice bounds.1

end Direct300.S4235
