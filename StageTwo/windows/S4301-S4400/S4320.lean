import Direct300.Schedule

namespace Direct300.S4320

def slice : Slice := ⟨15327407733, 15330792756, 50288981704, 50300626713, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211564 := by decide +kernel

def plan : Schedule 15327407733 15330792756 50288981704 50300626713 :=
  .leaf slice bounds.1

end Direct300.S4320
