import Direct300.Schedule

namespace Direct300.S3972

def slice : Slice := ⟨14147255640, 14150653255, 46236518425, 46248163433, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212351 := by decide +kernel

def plan : Schedule 14147255640 14150653255 46236518425 46248163433 :=
  .leaf slice bounds.1

end Direct300.S3972
