import Direct300.Schedule

namespace Direct300.S3207

def slice : Slice := ⟨11536115620, 11539545731, 37328086211, 37339731223, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214382 := by decide +kernel

def plan : Schedule 11536115620 11539545731 37328086211 37339731223 :=
  .leaf slice bounds.1

end Direct300.S3207
