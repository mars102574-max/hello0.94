import Direct300.Schedule

namespace Direct300.S4304

def slice : Slice := ⟨15273242656, 15276628233, 50102661557, 50114306564, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 211599 := by decide +kernel

def plan : Schedule 15273242656 15276628233 50102661557 50114306564 :=
  .leaf slice bounds.1

end Direct300.S4304
