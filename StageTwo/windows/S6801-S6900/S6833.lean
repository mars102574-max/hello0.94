import Direct300.Schedule

namespace Direct300.S6833

def slice : Slice := ⟨23741887016, 23745204574, 79550280622, 79561924575, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 207348 := by decide +kernel

def plan : Schedule 23741887016 23745204574 79550280622 79561924575 :=
  .leaf slice bounds.1

end Direct300.S6833
