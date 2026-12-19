import Direct300.Schedule

namespace Direct300.S6397

def slice : Slice := ⟨22293381751, 22296708805, 74473518683, 74485162633, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207941 := by decide +kernel

def plan : Schedule 22293381751 22296708805 74473518683 74485162633 :=
  .leaf slice bounds.1

end Direct300.S6397
