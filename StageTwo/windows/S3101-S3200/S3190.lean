import Direct300.Schedule

namespace Direct300.S3190

def slice : Slice := ⟨11477796416, 11481227341, 37130121052, 37141766060, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214433 := by decide +kernel

def plan : Schedule 11477796416 11481227341 37130121052 37141766060 :=
  .leaf slice bounds.1

end Direct300.S3190
