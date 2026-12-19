import Direct300.Schedule

namespace Direct300.S3062

def slice : Slice := ⟨11038235073, 11041672291, 35639559846, 35651204854, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214827 := by decide +kernel

def plan : Schedule 11038235073 11041672291 35639559846 35651204854 :=
  .leaf slice bounds.1

end Direct300.S3062
