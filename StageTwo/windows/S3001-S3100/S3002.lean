import Direct300.Schedule

namespace Direct300.S3002

def slice : Slice := ⟨10831909318, 10835349585, 34940859278, 34952504287, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215017 := by decide +kernel

def plan : Schedule 10831909318 10835349585 34940859278 34952504287 :=
  .leaf slice bounds.1

end Direct300.S3002
