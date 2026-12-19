import Direct300.Schedule

namespace Direct300.S0711

def slice : Slice := ⟨2749267462, 2752940597, 8268440908, 8280072875, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 229571 := by decide +kernel

def plan : Schedule 2749267462 2752940597 8268440908 8280072875 :=
  .leaf slice bounds.1

end Direct300.S0711
