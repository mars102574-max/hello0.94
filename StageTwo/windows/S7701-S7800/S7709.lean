import Direct300.Schedule

namespace Direct300.S7709

def slice : Slice := ⟨26640361296, 26643661616, 89750380304, 89762024254, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206270 := by decide +kernel

def plan : Schedule 26640361296 26643661616 89750380304 89762024254 :=
  .leaf slice bounds.1

end Direct300.S7709
