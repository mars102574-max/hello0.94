import Direct300.Schedule

namespace Direct300.S3718

def slice : Slice := ⟨13283004871, 13286412459, 43278686031, 43290331038, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 212975 := by decide +kernel

def plan : Schedule 13283004871 13286412459 43278686031 43290331038 :=
  .leaf slice bounds.1

end Direct300.S3718
