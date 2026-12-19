import Direct300.Schedule

namespace Direct300.S3202

def slice : Slice := ⟨11518964351, 11522394701, 37269861164, 37281506175, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214397 := by decide +kernel

def plan : Schedule 11518964351 11522394701 37269861164 37281506175 :=
  .leaf slice bounds.1

end Direct300.S3202
