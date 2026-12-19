import Direct300.Schedule

namespace Direct300.S4281

def slice : Slice := ⟨15195364773, 15198751151, 49834826340, 49846471348, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211649 := by decide +kernel

def plan : Schedule 15195364773 15198751151 49834826340 49846471348 :=
  .leaf slice bounds.1

end Direct300.S4281
