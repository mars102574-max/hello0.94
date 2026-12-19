import Direct300.Schedule

namespace Direct300.S3543

def slice : Slice := ⟨12686038971, 12689453872, 41240809379, 41252454389, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213432 := by decide +kernel

def plan : Schedule 12686038971 12689453872 41240809379 41252454389 :=
  .leaf slice bounds.1

end Direct300.S3543
