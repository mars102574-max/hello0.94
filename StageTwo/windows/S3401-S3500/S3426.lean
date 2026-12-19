import Direct300.Schedule

namespace Direct300.S3426

def slice : Slice := ⟨12286195832, 12289615844, 39878343277, 39889988286, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213751 := by decide +kernel

def plan : Schedule 12286195832 12289615844 39878343277 39889988286 :=
  .leaf slice bounds.1

end Direct300.S3426
