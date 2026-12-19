import Direct300.Schedule

namespace Direct300.S3097

def slice : Slice := ⟨11158507917, 11161943387, 36047135174, 36058780185, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214717 := by decide +kernel

def plan : Schedule 11158507917 11161943387 36047135174 36058780185 :=
  .leaf slice bounds.1

end Direct300.S3097
