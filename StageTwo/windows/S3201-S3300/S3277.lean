import Direct300.Schedule

namespace Direct300.S3277

def slice : Slice := ⟨11776108789, 11779535592, 38143236871, 38154881880, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214176 := by decide +kernel

def plan : Schedule 11776108789 11779535592 38143236871 38154881880 :=
  .leaf slice bounds.1

end Direct300.S3277
