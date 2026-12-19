import Direct300.Schedule

namespace Direct300.S3197

def slice : Slice := ⟨11501811885, 11505242474, 37211636119, 37223281128, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214412 := by decide +kernel

def plan : Schedule 11501811885 11505242474 37211636119 37223281128 :=
  .leaf slice bounds.1

end Direct300.S3197
