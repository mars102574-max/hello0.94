import Direct300.Schedule

namespace Direct300.S0532

def slice : Slice := ⟨2087382984, 2091107635, 6186318346, 6197950315, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 232791 := by decide +kernel

def plan : Schedule 2087382984 2091107635 6186318346 6197950315 :=
  .leaf slice bounds.1

end Direct300.S0532
