import Direct300.Schedule

namespace Direct300.S6557

def slice : Slice := ⟨22825425717, 22828749207, 76336550587, 76348194538, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207719 := by decide +kernel

def plan : Schedule 22825425717 22828749207 76336550587 76348194538 :=
  .leaf slice bounds.1

end Direct300.S6557
