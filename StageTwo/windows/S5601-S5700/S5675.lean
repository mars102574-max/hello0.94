import Direct300.Schedule

namespace Direct300.S5675

def slice : Slice := ⟨19885099968, 19888444407, 66066587212, 66078231160, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209028 := by decide +kernel

def plan : Schedule 19885099968 19888444407 66066587212 66078231160 :=
  .leaf slice bounds.1

end Direct300.S5675
