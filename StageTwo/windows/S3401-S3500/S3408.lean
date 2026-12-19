import Direct300.Schedule

namespace Direct300.S3408

def slice : Slice := ⟨12224627992, 12228048807, 39668733106, 39680378115, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213801 := by decide +kernel

def plan : Schedule 12224627992 12228048807 39668733106 39680378115 :=
  .leaf slice bounds.1

end Direct300.S3408
