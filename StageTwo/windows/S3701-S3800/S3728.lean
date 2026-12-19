import Direct300.Schedule

namespace Direct300.S3728

def slice : Slice := ⟨13317078927, 13320486109, 43395136124, 43406781131, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 212949 := by decide +kernel

def plan : Schedule 13317078927 13320486109 43395136124 43406781131 :=
  .leaf slice bounds.1

end Direct300.S3728
