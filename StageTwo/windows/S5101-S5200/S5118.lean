import Direct300.Schedule

namespace Direct300.S5118

def slice : Slice := ⟨18018101930, 18021461510, 59580907392, 59592551342, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209974 := by decide +kernel

def plan : Schedule 18018101930 18021461510 59580907392 59592551342 :=
  .leaf slice bounds.1

end Direct300.S5118
