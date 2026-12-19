import Direct300.Schedule

namespace Direct300.S3361

def slice : Slice := ⟨12063798946, 12067221880, 39121417665, 39133062674, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213934 := by decide +kernel

def plan : Schedule 12063798946 12067221880 39121417665 39133062674 :=
  .leaf slice bounds.1

end Direct300.S3361
