import Direct300.Schedule

namespace Direct300.S3866

def slice : Slice := ⟨13786891418, 13790293109, 45002147424, 45013792434, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212606 := by decide +kernel

def plan : Schedule 13786891418 13790293109 45002147424 45013792434 :=
  .leaf slice bounds.1

end Direct300.S3866
