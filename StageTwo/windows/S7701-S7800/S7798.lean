import Direct300.Schedule

namespace Direct300.S7798

def slice : Slice := ⟨26934017854, 26937316543, 90786691802, 90798335752, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206169 := by decide +kernel

def plan : Schedule 26934017854 26937316543 90786691802 90798335752 :=
  .leaf slice bounds.1

end Direct300.S7798
