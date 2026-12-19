import Direct300.Schedule

namespace Direct300.S3935

def slice : Slice := ⟨14021517137, 14024916162, 45805653076, 45817298086, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212440 := by decide +kernel

def plan : Schedule 14021517137 14024916162 45805653076 45817298086 :=
  .leaf slice bounds.1

end Direct300.S3935
