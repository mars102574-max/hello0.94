import Direct300.Schedule

namespace Direct300.S3705

def slice : Slice := ⟨13238702509, 13242110628, 43127300908, 43138945918, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213008 := by decide +kernel

def plan : Schedule 13238702509 13242110628 43127300908 43138945918 :=
  .leaf slice bounds.1

end Direct300.S3705
