import Direct300.Schedule

namespace Direct300.S3326

def slice : Slice := ⟨11943967516, 11947392049, 38713842334, 38725487342, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214034 := by decide +kernel

def plan : Schedule 11943967516 11947392049 38713842334 38725487342 :=
  .leaf slice bounds.1

end Direct300.S3326
