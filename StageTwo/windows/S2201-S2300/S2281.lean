import Direct300.Schedule

namespace Direct300.S2281

def slice : Slice := ⟨8336769285, 8340252423, 26544807480, 26556452489, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217697 := by decide +kernel

def plan : Schedule 8336769285 8340252423 26544807480 26556452489 :=
  .leaf slice bounds.1

end Direct300.S2281
