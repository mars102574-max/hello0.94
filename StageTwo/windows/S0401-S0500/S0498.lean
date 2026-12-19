import Direct300.Schedule

namespace Direct300.S0498

def slice : Slice := ⟨1960538563, 1964275141, 5790831378, 5802463348, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 233537 := by decide +kernel

def plan : Schedule 1960538563 1964275141 5790831378 5802463348 :=
  .leaf slice bounds.1

end Direct300.S0498
