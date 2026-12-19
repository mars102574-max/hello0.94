import Direct300.Schedule

namespace Direct300.S3783

def slice : Slice := ⟨13504413991, 13507818959, 44035611643, 44047256653, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212811 := by decide +kernel

def plan : Schedule 13504413991 13507818959 44035611643 44047256653 :=
  .leaf slice bounds.1

end Direct300.S3783
