import Direct300.Schedule

namespace Direct300.S3323

def slice : Slice := ⟨11933693640, 11937118312, 38678907304, 38690552317, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 214042 := by decide +kernel

def plan : Schedule 11933693640 11937118312 38678907304 38690552317 :=
  .leaf slice bounds.1

end Direct300.S3323
