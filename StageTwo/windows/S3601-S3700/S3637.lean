import Direct300.Schedule

namespace Direct300.S3637

def slice : Slice := ⟨13006853914, 13010264840, 42335440266, 42347085276, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213183 := by decide +kernel

def plan : Schedule 13006853914 13010264840 42335440266 42347085276 :=
  .leaf slice bounds.1

end Direct300.S3637
