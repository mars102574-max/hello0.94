import Direct300.Schedule

namespace Direct300.S5580

def slice : Slice := ⟨19567260276, 19570607181, 64960412017, 64972055969, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209182 := by decide +kernel

def plan : Schedule 19567260276 19570607181 64960412017 64972055969 :=
  .leaf slice bounds.1

end Direct300.S5580
