import Direct300.Schedule

namespace Direct300.S4053

def slice : Slice := ⟨14422340644, 14425735225, 47179764188, 47191409200, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 212162 := by decide +kernel

def plan : Schedule 14422340644 14425735225 47179764188 47191409200 :=
  .leaf slice bounds.1

end Direct300.S4053
