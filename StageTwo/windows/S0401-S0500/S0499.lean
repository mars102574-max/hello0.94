import Direct300.Schedule

namespace Direct300.S0499

def slice : Slice := ⟨1964275141, 1968011355, 5802463348, 5814095316, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 233514 := by decide +kernel

def plan : Schedule 1964275141 1968011355 5802463348 5814095316 :=
  .leaf slice bounds.1

end Direct300.S0499
