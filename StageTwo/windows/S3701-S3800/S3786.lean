import Direct300.Schedule

namespace Direct300.S3786

def slice : Slice := ⟨13514628774, 13518033622, 44070546672, 44082191683, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212803 := by decide +kernel

def plan : Schedule 13514628774 13518033622 44070546672 44082191683 :=
  .leaf slice bounds.1

end Direct300.S3786
