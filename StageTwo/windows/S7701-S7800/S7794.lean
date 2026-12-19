import Direct300.Schedule

namespace Direct300.S7794

def slice : Slice := ⟨26920822916, 26924121678, 90740116001, 90751759952, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206173 := by decide +kernel

def plan : Schedule 26920822916 26924121678 90740116001 90751759952 :=
  .leaf slice bounds.1

end Direct300.S7794
