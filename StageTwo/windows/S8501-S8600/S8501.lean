import Direct300.Schedule

namespace Direct300.S8501

def slice : Slice := ⟨29248641428, 29251927901, 98972388234, 98984032183, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205405 := by decide +kernel

def plan : Schedule 29248641428 29251927901 98972388234 98984032183 :=
  .leaf slice bounds.1

end Direct300.S8501
