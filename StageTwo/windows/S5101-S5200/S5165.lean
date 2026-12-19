import Direct300.Schedule

namespace Direct300.S5165

def slice : Slice := ⟨18175971183, 18179329418, 60128173014, 60139816966, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209890 := by decide +kernel

def plan : Schedule 18175971183 18179329418 60128173014 60139816966 :=
  .leaf slice bounds.1

end Direct300.S5165
