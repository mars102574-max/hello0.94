import Direct300.Schedule

namespace Direct300.S3881

def slice : Slice := ⟨13837912690, 13841313797, 45176822567, 45188467577, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212570 := by decide +kernel

def plan : Schedule 13837912690 13841313797 45176822567 45188467577 :=
  .leaf slice bounds.1

end Direct300.S3881
