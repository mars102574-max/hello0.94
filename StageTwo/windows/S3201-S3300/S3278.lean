import Direct300.Schedule

namespace Direct300.S3278

def slice : Slice := ⟨11779535592, 11782962349, 38154881880, 38166526892, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214173 := by decide +kernel

def plan : Schedule 11779535592 11782962349 38154881880 38166526892 :=
  .leaf slice bounds.1

end Direct300.S3278
