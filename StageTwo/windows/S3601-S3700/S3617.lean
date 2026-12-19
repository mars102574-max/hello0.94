import Direct300.Schedule

namespace Direct300.S3617

def slice : Slice := ⟨12938626629, 12942038391, 42102540078, 42114185088, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213236 := by decide +kernel

def plan : Schedule 12938626629 12942038391 42102540078 42114185088 :=
  .leaf slice bounds.1

end Direct300.S3617
