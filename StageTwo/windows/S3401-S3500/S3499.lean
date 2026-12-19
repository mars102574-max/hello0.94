import Direct300.Schedule

namespace Direct300.S3499

def slice : Slice := ⟨12535740672, 12539157473, 40728428966, 40740073974, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213551 := by decide +kernel

def plan : Schedule 12535740672 12539157473 40728428966 40740073974 :=
  .leaf slice bounds.1

end Direct300.S3499
