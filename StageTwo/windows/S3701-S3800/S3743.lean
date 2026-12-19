import Direct300.Schedule

namespace Direct300.S3743

def slice : Slice := ⟨13368182404, 13371588979, 43569811265, 43581456275, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212911 := by decide +kernel

def plan : Schedule 13368182404 13371588979 43569811265 43581456275 :=
  .leaf slice bounds.1

end Direct300.S3743
