import Direct300.Schedule

namespace Direct300.S3525

def slice : Slice := ⟨12624563407, 12627979082, 41031199211, 41042844221, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213480 := by decide +kernel

def plan : Schedule 12624563407 12627979082 41031199211 41042844221 :=
  .leaf slice bounds.1

end Direct300.S3525
