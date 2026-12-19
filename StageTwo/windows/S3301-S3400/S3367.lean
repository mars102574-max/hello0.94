import Direct300.Schedule

namespace Direct300.S3367

def slice : Slice := ⟨12084335870, 12087758532, 39191287720, 39202932729, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213917 := by decide +kernel

def plan : Schedule 12084335870 12087758532 39191287720 39202932729 :=
  .leaf slice bounds.1

end Direct300.S3367
