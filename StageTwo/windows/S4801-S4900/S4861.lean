import Direct300.Schedule

namespace Direct300.S4861

def slice : Slice := ⟨17153718570, 17157085751, 56588412395, 56600056345, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210449 := by decide +kernel

def plan : Schedule 17153718570 17157085751 56588412395 56600056345 :=
  .leaf slice bounds.1

end Direct300.S4861
