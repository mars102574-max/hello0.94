import Direct300.Schedule

namespace Direct300.S3329

def slice : Slice := ⟨11954240978, 11957665374, 38748777362, 38760422372, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214025 := by decide +kernel

def plan : Schedule 11954240978 11957665374 38748777362 38760422372 :=
  .leaf slice bounds.1

end Direct300.S3329
