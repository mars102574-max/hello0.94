import Direct300.Schedule

namespace Direct300.S3807

def slice : Slice := ⟨13586122211, 13589526223, 44315091868, 44326736877, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212751 := by decide +kernel

def plan : Schedule 13586122211 13589526223 44315091868 44326736877 :=
  .leaf slice bounds.1

end Direct300.S3807
