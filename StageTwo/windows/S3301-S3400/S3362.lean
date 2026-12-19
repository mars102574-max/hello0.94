import Direct300.Schedule

namespace Direct300.S3362

def slice : Slice := ⟨12067221880, 12070644769, 39133062674, 39144707684, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213931 := by decide +kernel

def plan : Schedule 12067221880 12070644769 39133062674 39144707684 :=
  .leaf slice bounds.1

end Direct300.S3362
