import Direct300.Schedule

namespace Direct300.S3006

def slice : Slice := ⟨10845670079, 10849110140, 34987439319, 34999084325, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 215004 := by decide +kernel

def plan : Schedule 10845670079 10849110140 34987439319 34999084325 :=
  .leaf slice bounds.1

end Direct300.S3006
