import Direct300.Schedule

namespace Direct300.S3975

def slice : Slice := ⟨14157448373, 14160845875, 46271453453, 46283098463, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212344 := by decide +kernel

def plan : Schedule 14157448373 14160845875 46271453453 46283098463 :=
  .leaf slice bounds.1

end Direct300.S3975
