import Direct300.Schedule

namespace Direct300.S3200

def slice : Slice := ⟨11512103508, 11515533954, 37246571145, 37258216157, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214403 := by decide +kernel

def plan : Schedule 11512103508 11515533954 37246571145 37258216157 :=
  .leaf slice bounds.1

end Direct300.S3200
