import Direct300.Schedule

namespace Direct300.S3201

def slice : Slice := ⟨11515533954, 11518964351, 37258216157, 37269861164, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 214400 := by decide +kernel

def plan : Schedule 11515533954 11518964351 37258216157 37269861164 :=
  .leaf slice bounds.1

end Direct300.S3201
