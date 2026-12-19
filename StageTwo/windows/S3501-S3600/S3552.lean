import Direct300.Schedule

namespace Direct300.S3552

def slice : Slice := ⟨12716771536, 12720186051, 41345614466, 41357259474, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213408 := by decide +kernel

def plan : Schedule 12716771536 12720186051 41345614466 41357259474 :=
  .leaf slice bounds.1

end Direct300.S3552
