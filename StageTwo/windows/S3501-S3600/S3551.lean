import Direct300.Schedule

namespace Direct300.S3551

def slice : Slice := ⟨12713356978, 12716771536, 41333969456, 41345614466, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213410 := by decide +kernel

def plan : Schedule 12713356978 12716771536 41333969456 41345614466 :=
  .leaf slice bounds.1

end Direct300.S3551
