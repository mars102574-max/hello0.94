import Direct300.Schedule

namespace Direct300.S6104

def slice : Slice := ⟨21317565989, 21320899828, 71061841507, 71073485456, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208365 := by decide +kernel

def plan : Schedule 21317565989 21320899828 71061841507 71073485456 :=
  .leaf slice bounds.1

end Direct300.S6104
