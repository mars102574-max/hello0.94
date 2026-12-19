import Direct300.Schedule

namespace Direct300.S0889

def slice : Slice := ⟨3399515851, 3403150233, 10338931500, 10350563468, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 227149 := by decide +kernel

def plan : Schedule 3399515851 3403150233 10338931500 10350563468 :=
  .leaf slice bounds.1

end Direct300.S0889
