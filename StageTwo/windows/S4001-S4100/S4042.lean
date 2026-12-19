import Direct300.Schedule

namespace Direct300.S4042

def slice : Slice := ⟨14384997812, 14388392800, 47051669086, 47063314093, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 212187 := by decide +kernel

def plan : Schedule 14384997812 14388392800 47051669086 47063314093 :=
  .leaf slice bounds.1

end Direct300.S4042
