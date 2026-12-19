import Direct300.Schedule

namespace Direct300.S3690

def slice : Slice := ⟨13187575815, 13190984548, 42952625766, 42964270776, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213046 := by decide +kernel

def plan : Schedule 13187575815 13190984548 42952625766 42964270776 :=
  .leaf slice bounds.1

end Direct300.S3690
