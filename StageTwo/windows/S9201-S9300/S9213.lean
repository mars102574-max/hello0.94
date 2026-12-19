import Direct300.Schedule

namespace Direct300.S9213

def slice : Slice := ⟨31584533415, 31587808585, 107262880208, 107274524160, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204699 := by decide +kernel

def plan : Schedule 31584533415 31587808585 107262880208 107274524160 :=
  .leaf slice bounds.1

end Direct300.S9213
