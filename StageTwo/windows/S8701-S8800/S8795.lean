import Direct300.Schedule

namespace Direct300.S8795

def slice : Slice := ⟨30214158838, 30217440524, 102395709356, 102407353308, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205106 := by decide +kernel

def plan : Schedule 30214158838 30217440524 102395709356 102407353308 :=
  .leaf slice bounds.1

end Direct300.S8795
