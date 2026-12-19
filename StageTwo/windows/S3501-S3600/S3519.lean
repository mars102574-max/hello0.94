import Direct300.Schedule

namespace Direct300.S3519

def slice : Slice := ⟨12604068450, 12607484384, 40961329154, 40972974164, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213496 := by decide +kernel

def plan : Schedule 12604068450 12607484384 40961329154 40972974164 :=
  .leaf slice bounds.1

end Direct300.S3519
