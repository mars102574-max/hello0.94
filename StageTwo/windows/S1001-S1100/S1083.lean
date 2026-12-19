import Direct300.Schedule

namespace Direct300.S1083

def slice : Slice := ⟨4101228345, 4104829143, 12595533606, 12607165574, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 225050 := by decide +kernel

def plan : Schedule 4101228345 4104829143 12595533606 12607165574 :=
  .leaf slice bounds.1

end Direct300.S1083
