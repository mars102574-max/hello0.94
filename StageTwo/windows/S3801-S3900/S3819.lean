import Direct300.Schedule

namespace Direct300.S3819

def slice : Slice := ⟨13626967741, 13630371278, 44454831982, 44466476992, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212722 := by decide +kernel

def plan : Schedule 13626967741 13630371278 44454831982 44466476992 :=
  .leaf slice bounds.1

end Direct300.S3819
