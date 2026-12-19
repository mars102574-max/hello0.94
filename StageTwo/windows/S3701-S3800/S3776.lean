import Direct300.Schedule

namespace Direct300.S3776

def slice : Slice := ⟨13480578099, 13483983346, 43954096578, 43965741585, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 212828 := by decide +kernel

def plan : Schedule 13480578099 13483983346 43954096578 43965741585 :=
  .leaf slice bounds.1

end Direct300.S3776
