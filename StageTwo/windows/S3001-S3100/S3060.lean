import Direct300.Schedule

namespace Direct300.S3060

def slice : Slice := ⟨11031360486, 11034797804, 35616269828, 35627914834, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 214833 := by decide +kernel

def plan : Schedule 11031360486 11034797804 35616269828 35627914834 :=
  .leaf slice bounds.1

end Direct300.S3060
