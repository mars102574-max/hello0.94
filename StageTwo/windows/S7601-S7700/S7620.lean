import Direct300.Schedule

namespace Direct300.S7620

def slice : Slice := ⟨26346558640, 26349860612, 88714068806, 88725712756, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206374 := by decide +kernel

def plan : Schedule 26346558640 26349860612 88714068806 88725712756 :=
  .leaf slice bounds.1

end Direct300.S7620
