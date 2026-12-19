import Direct300.Schedule

namespace Direct300.S9205

def slice : Slice := ⟨31558331511, 31561606803, 107169728613, 107181372565, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204706 := by decide +kernel

def plan : Schedule 31558331511 31561606803 107169728613 107181372565 :=
  .leaf slice bounds.1

end Direct300.S9205
