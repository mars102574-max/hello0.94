import Direct300.Schedule

namespace Direct300.S4497

def slice : Slice := ⟨15925987205, 15929365933, 52350014811, 52361658763, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 211171 := by decide +kernel

def plan : Schedule 15925987205 15929365933 52350014811 52361658763 :=
  .leaf slice bounds.1

end Direct300.S4497
