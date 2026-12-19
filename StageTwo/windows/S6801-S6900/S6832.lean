import Direct300.Schedule

namespace Direct300.S6832

def slice : Slice := ⟨23738569438, 23741887016, 79538636674, 79550280622, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207349 := by decide +kernel

def plan : Schedule 23738569438 23741887016 79538636674 79550280622 :=
  .leaf slice bounds.1

end Direct300.S6832
