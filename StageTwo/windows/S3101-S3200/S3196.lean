import Direct300.Schedule

namespace Direct300.S3196

def slice : Slice := ⟨11498381247, 11501811885, 37199991107, 37211636119, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214415 := by decide +kernel

def plan : Schedule 11498381247 11501811885 37199991107 37211636119 :=
  .leaf slice bounds.1

end Direct300.S3196
