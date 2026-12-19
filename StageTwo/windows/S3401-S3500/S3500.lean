import Direct300.Schedule

namespace Direct300.S3500

def slice : Slice := ⟨12539157473, 12542574231, 40740073974, 40751718985, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213548 := by decide +kernel

def plan : Schedule 12539157473 12542574231 40740073974 40751718985 :=
  .leaf slice bounds.1

end Direct300.S3500
