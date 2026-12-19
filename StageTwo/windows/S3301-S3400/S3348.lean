import Direct300.Schedule

namespace Direct300.S3348

def slice : Slice := ⟨12019296660, 12022720186, 38970032541, 38981677550, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213971 := by decide +kernel

def plan : Schedule 12019296660 12022720186 38970032541 38981677550 :=
  .leaf slice bounds.1

end Direct300.S3348
