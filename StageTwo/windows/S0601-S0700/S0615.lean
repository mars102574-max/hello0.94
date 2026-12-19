import Direct300.Schedule

namespace Direct300.S0615

def slice : Slice := ⟨2395437712, 2399136438, 7151771824, 7163403792, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 231171 := by decide +kernel

def plan : Schedule 2395437712 2399136438 7151771824 7163403792 :=
  .leaf slice bounds.1

end Direct300.S0615
