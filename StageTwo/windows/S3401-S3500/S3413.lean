import Direct300.Schedule

namespace Direct300.S3413

def slice : Slice := ⟨12241731621, 12245152213, 39726958155, 39738603166, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213787 := by decide +kernel

def plan : Schedule 12241731621 12245152213 39726958155 39738603166 :=
  .leaf slice bounds.1

end Direct300.S3413
