import Direct300.Schedule

namespace Direct300.S7799

def slice : Slice := ⟨26937316543, 26940615213, 90798335752, 90809979699, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206167 := by decide +kernel

def plan : Schedule 26937316543 26940615213 90798335752 90809979699 :=
  .leaf slice bounds.1

end Direct300.S7799
