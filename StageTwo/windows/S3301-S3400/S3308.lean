import Direct300.Schedule

namespace Direct300.S3308

def slice : Slice := ⟨11882318043, 11885743406, 38504232165, 38515877175, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214086 := by decide +kernel

def plan : Schedule 11882318043 11885743406 38504232165 38515877175 :=
  .leaf slice bounds.1

end Direct300.S3308
