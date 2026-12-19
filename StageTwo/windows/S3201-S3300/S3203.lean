import Direct300.Schedule

namespace Direct300.S3203

def slice : Slice := ⟨11522394701, 11525825002, 37281506175, 37293151183, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214394 := by decide +kernel

def plan : Schedule 11522394701 11525825002 37281506175 37293151183 :=
  .leaf slice bounds.1

end Direct300.S3203
