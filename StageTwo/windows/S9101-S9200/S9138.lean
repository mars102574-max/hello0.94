import Direct300.Schedule

namespace Direct300.S9138

def slice : Slice := ⟨31338852242, 31342128557, 106389584006, 106401227954, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204770 := by decide +kernel

def plan : Schedule 31338852242 31342128557 106389584006 106401227954 :=
  .leaf slice bounds.1

end Direct300.S9138
