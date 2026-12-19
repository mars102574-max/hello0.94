import Direct300.Schedule

namespace Direct300.S0050

def slice : Slice := ⟨220501031, 224728398, 574610070, 586305503, 11695433⟩

theorem bounds : slice.Valid ∧ slice.pages = 264211 := by decide +kernel

def plan : Schedule 220501031 224728398 574610070 586305503 :=
  .leaf slice bounds.1

end Direct300.S0050
