import Direct300.Schedule

namespace Direct300.S3706

def slice : Slice := ⟨13242110628, 13245518706, 43138945918, 43150590927, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213005 := by decide +kernel

def plan : Schedule 13242110628 13245518706 43138945918 43150590927 :=
  .leaf slice bounds.1

end Direct300.S3706
