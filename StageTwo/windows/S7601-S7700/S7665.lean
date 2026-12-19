import Direct300.Schedule

namespace Direct300.S7665

def slice : Slice := ⟨26495128919, 26498430053, 89238046530, 89249690480, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206321 := by decide +kernel

def plan : Schedule 26495128919 26498430053 89238046530 89249690480 :=
  .leaf slice bounds.1

end Direct300.S7665
