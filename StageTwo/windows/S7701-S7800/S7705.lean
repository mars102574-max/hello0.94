import Direct300.Schedule

namespace Direct300.S7705

def slice : Slice := ⟨26627159831, 26630460225, 89703804505, 89715448455, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206275 := by decide +kernel

def plan : Schedule 26627159831 26630460225 89703804505 89715448455 :=
  .leaf slice bounds.1

end Direct300.S7705
