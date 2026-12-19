import Direct300.Schedule

namespace Direct300.S0044

def slice : Slice := ⟨195034816, 199291917, 504437463, 516132895, 11695432⟩

theorem bounds : slice.Valid ∧ slice.pages = 266069 := by decide +kernel

def plan : Schedule 195034816 199291917 504437463 516132895 :=
  .leaf slice bounds.1

end Direct300.S0044
