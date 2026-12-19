import Direct300.Schedule

namespace Direct300.S3052

def slice : Slice := ⟨11003860123, 11007297845, 35523109751, 35534754761, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214858 := by decide +kernel

def plan : Schedule 11003860123 11007297845 35523109751 35534754761 :=
  .leaf slice bounds.1

end Direct300.S3052
