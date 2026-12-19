import Direct300.Schedule

namespace Direct300.S6038

def slice : Slice := ⟨21097479880, 21100815297, 70293340845, 70304984797, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208464 := by decide +kernel

def plan : Schedule 21097479880 21100815297 70293340845 70304984797 :=
  .leaf slice bounds.1

end Direct300.S6038
