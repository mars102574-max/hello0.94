import Direct300.Schedule

namespace Direct300.S0494

def slice : Slice := ⟨1945588602, 1949326641, 5744303500, 5755935469, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 233628 := by decide +kernel

def plan : Schedule 1945588602 1949326641 5744303500 5755935469 :=
  .leaf slice bounds.1

end Direct300.S0494
