import Direct300.Schedule

namespace Direct300.S3806

def slice : Slice := ⟨13582718160, 13586122211, 44303446861, 44315091868, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 212754 := by decide +kernel

def plan : Schedule 13582718160 13586122211 44303446861 44315091868 :=
  .leaf slice bounds.1

end Direct300.S3806
