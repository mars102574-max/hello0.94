import Direct300.Schedule

namespace Direct300.S7774

def slice : Slice := ⟨26854843852, 26858142978, 90507237016, 90518880963, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206196 := by decide +kernel

def plan : Schedule 26854843852 26858142978 90507237016 90518880963 :=
  .leaf slice bounds.1

end Direct300.S7774
