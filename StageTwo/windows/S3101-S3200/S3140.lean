import Direct300.Schedule

namespace Direct300.S3140

def slice : Slice := ⟨11306188486, 11309621837, 36547870578, 36559515590, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214585 := by decide +kernel

def plan : Schedule 11306188486 11309621837 36547870578 36559515590 :=
  .leaf slice bounds.1

end Direct300.S3140
