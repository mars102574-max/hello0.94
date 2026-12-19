import Direct300.Schedule

namespace Direct300.S3582

def slice : Slice := ⟨12819188441, 12822601679, 41694964746, 41706609756, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213328 := by decide +kernel

def plan : Schedule 12819188441 12822601679 41694964746 41706609756 :=
  .leaf slice bounds.1

end Direct300.S3582
