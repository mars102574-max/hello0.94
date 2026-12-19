import Direct300.Schedule

namespace Direct300.S7427

def slice : Slice := ⟨25708925202, 25712230828, 86466786571, 86478430519, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206602 := by decide +kernel

def plan : Schedule 25708925202 25712230828 86466786571 86478430519 :=
  .leaf slice bounds.1

end Direct300.S7427
