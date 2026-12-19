import Direct300.Schedule

namespace Direct300.S3128

def slice : Slice := ⟨11264984463, 11268418401, 36408130469, 36419775476, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 214622 := by decide +kernel

def plan : Schedule 11264984463 11268418401 36408130469 36419775476 :=
  .leaf slice bounds.1

end Direct300.S3128
