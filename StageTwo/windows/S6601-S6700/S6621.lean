import Direct300.Schedule

namespace Direct300.S6621

def slice : Slice := ⟨23038084882, 23041406972, 77081763351, 77093407300, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207631 := by decide +kernel

def plan : Schedule 23038084882 23041406972 77081763351 77093407300 :=
  .leaf slice bounds.1

end Direct300.S6621
