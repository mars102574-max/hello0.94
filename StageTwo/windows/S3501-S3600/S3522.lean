import Direct300.Schedule

namespace Direct300.S3522

def slice : Slice := ⟨12614316123, 12617731927, 40996264183, 41007909189, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 213488 := by decide +kernel

def plan : Schedule 12614316123 12617731927 40996264183 41007909189 :=
  .leaf slice bounds.1

end Direct300.S3522
