import Direct300.Schedule

namespace Direct300.S3521

def slice : Slice := ⟨12610900275, 12614316123, 40984619173, 40996264183, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213491 := by decide +kernel

def plan : Schedule 12610900275 12614316123 40984619173 40996264183 :=
  .leaf slice bounds.1

end Direct300.S3521
