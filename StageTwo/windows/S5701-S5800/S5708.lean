import Direct300.Schedule

namespace Direct300.S5708

def slice : Slice := ⟨19995452915, 19998796509, 66450837541, 66462481492, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208975 := by decide +kernel

def plan : Schedule 19995452915 19998796509 66450837541 66462481492 :=
  .leaf slice bounds.1

end Direct300.S5708
