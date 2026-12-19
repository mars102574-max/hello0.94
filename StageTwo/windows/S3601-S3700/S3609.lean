import Direct300.Schedule

namespace Direct300.S3609

def slice : Slice := ⟨12911331022, 12914743120, 42009380001, 42021025012, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213257 := by decide +kernel

def plan : Schedule 12911331022 12914743120 42009380001 42021025012 :=
  .leaf slice bounds.1

end Direct300.S3609
