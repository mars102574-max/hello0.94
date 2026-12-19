import Direct300.Schedule

namespace Direct300.S3787

def slice : Slice := ⟨13518033622, 13521438429, 44082191683, 44093836688, 11645005⟩

theorem bounds : slice.Valid ∧ slice.pages = 212801 := by decide +kernel

def plan : Schedule 13518033622 13521438429 44082191683 44093836688 :=
  .leaf slice bounds.1

end Direct300.S3787
