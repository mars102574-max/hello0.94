import Direct300.Schedule

namespace Direct300.S5326

def slice : Slice := ⟨18716284196, 18719637921, 62002848870, 62014492818, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209608 := by decide +kernel

def plan : Schedule 18716284196 18719637921 62002848870 62014492818 :=
  .leaf slice bounds.1

end Direct300.S5326
