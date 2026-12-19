import Direct300.Schedule

namespace Direct300.S3550

def slice : Slice := ⟨12709942377, 12713356978, 41322324446, 41333969456, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213413 := by decide +kernel

def plan : Schedule 12709942377 12713356978 41322324446 41333969456 :=
  .leaf slice bounds.1

end Direct300.S3550
