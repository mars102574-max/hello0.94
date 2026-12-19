import Direct300.Schedule

namespace Direct300.S3536

def slice : Slice := ⟨12662133463, 12665548665, 41159294313, 41170939323, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213451 := by decide +kernel

def plan : Schedule 12662133463 12665548665 41159294313 41170939323 :=
  .leaf slice bounds.1

end Direct300.S3536
