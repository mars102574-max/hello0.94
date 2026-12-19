import Direct300.Schedule

namespace Direct300.S3885

def slice : Slice := ⟨13851516884, 13854917836, 45223402604, 45235047615, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212560 := by decide +kernel

def plan : Schedule 13851516884 13854917836 45223402604 45235047615 :=
  .leaf slice bounds.1

end Direct300.S3885
