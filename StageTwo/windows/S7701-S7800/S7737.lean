import Direct300.Schedule

namespace Direct300.S7737

def slice : Slice := ⟨26732763294, 26736063098, 90076410888, 90088054834, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206238 := by decide +kernel

def plan : Schedule 26732763294 26736063098 90076410888 90088054834 :=
  .leaf slice bounds.1

end Direct300.S7737
