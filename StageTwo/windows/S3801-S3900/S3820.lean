import Direct300.Schedule

namespace Direct300.S3820

def slice : Slice := ⟨13630371278, 13633774775, 44466476992, 44478122001, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212719 := by decide +kernel

def plan : Schedule 13630371278 13633774775 44466476992 44478122001 :=
  .leaf slice bounds.1

end Direct300.S3820
