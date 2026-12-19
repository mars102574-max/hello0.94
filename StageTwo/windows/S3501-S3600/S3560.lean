import Direct300.Schedule

namespace Direct300.S3560

def slice : Slice := ⟨12744086461, 12747500635, 41438774540, 41450419550, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213386 := by decide +kernel

def plan : Schedule 12744086461 12747500635 41438774540 41450419550 :=
  .leaf slice bounds.1

end Direct300.S3560
