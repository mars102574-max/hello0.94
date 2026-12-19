import Direct300.Schedule

namespace Direct300.S3971

def slice : Slice := ⟨14143857986, 14147255640, 46224873415, 46236518425, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212354 := by decide +kernel

def plan : Schedule 14143857986 14147255640 46224873415 46236518425 :=
  .leaf slice bounds.1

end Direct300.S3971
