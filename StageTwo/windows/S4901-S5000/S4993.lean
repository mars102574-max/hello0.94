import Direct300.Schedule

namespace Direct300.S4993

def slice : Slice := ⟨17597925935, 17601289159, 58125413715, 58137057667, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210202 := by decide +kernel

def plan : Schedule 17597925935 17601289159 58125413715 58137057667 :=
  .leaf slice bounds.1

end Direct300.S4993
