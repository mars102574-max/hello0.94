import Direct300.Schedule

namespace Direct300.S3195

def slice : Slice := ⟨11494950562, 11498381247, 37188346098, 37199991107, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214418 := by decide +kernel

def plan : Schedule 11494950562 11498381247 37188346098 37199991107 :=
  .leaf slice bounds.1

end Direct300.S3195
