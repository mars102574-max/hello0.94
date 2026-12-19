import Direct300.Schedule

namespace Direct300.S3272

def slice : Slice := ⟨11758974073, 11762401110, 38085011824, 38096656834, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214190 := by decide +kernel

def plan : Schedule 11758974073 11762401110 38085011824 38096656834 :=
  .leaf slice bounds.1

end Direct300.S3272
