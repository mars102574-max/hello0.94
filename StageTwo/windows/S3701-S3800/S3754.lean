import Direct300.Schedule

namespace Direct300.S3754

def slice : Slice := ⟨13405652506, 13409058637, 43697906370, 43709551380, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212884 := by decide +kernel

def plan : Schedule 13405652506 13409058637 43697906370 43709551380 :=
  .leaf slice bounds.1

end Direct300.S3754
