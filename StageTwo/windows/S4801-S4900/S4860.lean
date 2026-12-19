import Direct300.Schedule

namespace Direct300.S4860

def slice : Slice := ⟨17150351360, 17153718570, 56576768447, 56588412395, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210451 := by decide +kernel

def plan : Schedule 17150351360 17153718570 56576768447 56588412395 :=
  .leaf slice bounds.1

end Direct300.S4860
