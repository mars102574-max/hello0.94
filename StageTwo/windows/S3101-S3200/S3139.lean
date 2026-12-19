import Direct300.Schedule

namespace Direct300.S3139

def slice : Slice := ⟨11302755087, 11306188486, 36536225570, 36547870578, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214588 := by decide +kernel

def plan : Schedule 11302755087 11306188486 36536225570 36547870578 :=
  .leaf slice bounds.1

end Direct300.S3139
