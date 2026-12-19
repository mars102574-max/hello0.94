import Direct300.Schedule

namespace Direct300.S3309

def slice : Slice := ⟨11885743406, 11889168722, 38515877175, 38527522182, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 214083 := by decide +kernel

def plan : Schedule 11885743406 11889168722 38515877175 38527522182 :=
  .leaf slice bounds.1

end Direct300.S3309
