import Direct300.Schedule

namespace Direct300.S3930

def slice : Slice := ⟨14004521440, 14007920656, 45747428029, 45759073037, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212451 := by decide +kernel

def plan : Schedule 14004521440 14007920656 45747428029 45759073037 :=
  .leaf slice bounds.1

end Direct300.S3930
