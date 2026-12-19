import Direct300.Schedule

namespace Direct300.S3843

def slice : Slice := ⟨13708641737, 13712044328, 44734312210, 44745957220, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212662 := by decide +kernel

def plan : Schedule 13708641737 13712044328 44734312210 44745957220 :=
  .leaf slice bounds.1

end Direct300.S3843
