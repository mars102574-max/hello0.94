import Direct300.Schedule

namespace Direct300.S3622

def slice : Slice := ⟨12955685020, 12959096572, 42160765127, 42172410135, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213222 := by decide +kernel

def plan : Schedule 12955685020 12959096572 42160765127 42172410135 :=
  .leaf slice bounds.1

end Direct300.S3622
