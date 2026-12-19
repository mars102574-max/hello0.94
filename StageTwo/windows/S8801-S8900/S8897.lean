import Direct300.Schedule

namespace Direct300.S8897

def slice : Slice := ⟨30548808765, 30552088831, 103583392196, 103595036148, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205005 := by decide +kernel

def plan : Schedule 30548808765 30552088831 103583392196 103595036148 :=
  .leaf slice bounds.1

end Direct300.S8897
