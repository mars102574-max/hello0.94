import Direct300.Schedule

namespace Direct300.S3471

def slice : Slice := ⟨12440052532, 12443470556, 40402368700, 40414013709, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213627 := by decide +kernel

def plan : Schedule 12440052532 12443470556 40402368700 40414013709 :=
  .leaf slice bounds.1

end Direct300.S3471
