import Direct300.Schedule

namespace Direct300.S3001

def slice : Slice := ⟨10828469000, 10831909318, 34929214270, 34940859278, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215020 := by decide +kernel

def plan : Schedule 10828469000 10831909318 34929214270 34940859278 :=
  .leaf slice bounds.1

end Direct300.S3001
