import Direct300.Schedule

namespace Direct300.S3879

def slice : Slice := ⟨13831110360, 13834511544, 45153532550, 45165177556, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 212574 := by decide +kernel

def plan : Schedule 13831110360 13834511544 45153532550 45165177556 :=
  .leaf slice bounds.1

end Direct300.S3879
