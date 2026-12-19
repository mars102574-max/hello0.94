import Direct300.Schedule

namespace Direct300.S7578

def slice : Slice := ⟨26207858928, 26211161686, 88225022933, 88236666880, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206423 := by decide +kernel

def plan : Schedule 26207858928 26211161686 88225022933 88236666880 :=
  .leaf slice bounds.1

end Direct300.S7578
