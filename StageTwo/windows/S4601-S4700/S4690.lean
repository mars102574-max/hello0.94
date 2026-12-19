import Direct300.Schedule

namespace Direct300.S4690

def slice : Slice := ⟨16577477589, 16580850073, 54597297047, 54608940998, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210781 := by decide +kernel

def plan : Schedule 16577477589 16580850073 54597297047 54608940998 :=
  .leaf slice bounds.1

end Direct300.S4690
