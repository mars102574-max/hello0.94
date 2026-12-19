import Direct300.Schedule

namespace Direct300.S3206

def slice : Slice := ⟨11532685462, 11536115620, 37316441202, 37328086211, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214385 := by decide +kernel

def plan : Schedule 11532685462 11536115620 37316441202 37328086211 :=
  .leaf slice bounds.1

end Direct300.S3206
