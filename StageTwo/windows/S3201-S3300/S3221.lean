import Direct300.Schedule

namespace Direct300.S3221

def slice : Slice := ⟨11584132821, 11587562264, 37491116343, 37502761354, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214341 := by decide +kernel

def plan : Schedule 11584132821 11587562264 37491116343 37502761354 :=
  .leaf slice bounds.1

end Direct300.S3221
