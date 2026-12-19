import Direct300.Schedule

namespace Direct300.S3629

def slice : Slice := ⟨12979565007, 12982976267, 42242280190, 42253925200, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213204 := by decide +kernel

def plan : Schedule 12979565007 12982976267 42242280190 42253925200 :=
  .leaf slice bounds.1

end Direct300.S3629
