import Direct300.Schedule

namespace Direct300.S6934

def slice : Slice := ⟨24076854703, 24080170154, 80726319515, 80737963464, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207216 := by decide +kernel

def plan : Schedule 24076854703 24080170154 80726319515 80737963464 :=
  .leaf slice bounds.1

end Direct300.S6934
