import Direct300.Schedule

namespace Direct300.S3497

def slice : Slice := ⟨12528906939, 12532323827, 40705138946, 40716783955, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213556 := by decide +kernel

def plan : Schedule 12528906939 12532323827 40705138946 40716783955 :=
  .leaf slice bounds.1

end Direct300.S3497
