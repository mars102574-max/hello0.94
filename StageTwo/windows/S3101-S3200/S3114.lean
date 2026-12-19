import Direct300.Schedule

namespace Direct300.S3114

def slice : Slice := ⟨11216904158, 11220338786, 36245100335, 36256745346, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214665 := by decide +kernel

def plan : Schedule 11216904158 11220338786 36245100335 36256745346 :=
  .leaf slice bounds.1

end Direct300.S3114
