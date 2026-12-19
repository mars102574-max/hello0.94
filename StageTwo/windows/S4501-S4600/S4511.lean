import Direct300.Schedule

namespace Direct300.S4511

def slice : Slice := ⟨15973286378, 15976664643, 52513030102, 52524674054, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 211142 := by decide +kernel

def plan : Schedule 15973286378 15976664643 52513030102 52524674054 :=
  .leaf slice bounds.1

end Direct300.S4511
