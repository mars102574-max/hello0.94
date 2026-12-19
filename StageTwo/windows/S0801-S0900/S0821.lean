import Direct300.Schedule

namespace Direct300.S0821

def slice : Slice := ⟨3151911553, 3155559647, 9547957564, 9559589535, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 228006 := by decide +kernel

def plan : Schedule 3151911553 3155559647 9547957564 9559589535 :=
  .leaf slice bounds.1

end Direct300.S0821
