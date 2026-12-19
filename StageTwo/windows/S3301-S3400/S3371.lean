import Direct300.Schedule

namespace Direct300.S3371

def slice : Slice := ⟨12098026246, 12101448727, 39237867758, 39249512768, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213906 := by decide +kernel

def plan : Schedule 12098026246 12101448727 39237867758 39249512768 :=
  .leaf slice bounds.1

end Direct300.S3371
