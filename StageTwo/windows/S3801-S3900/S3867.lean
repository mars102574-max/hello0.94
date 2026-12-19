import Direct300.Schedule

namespace Direct300.S3867

def slice : Slice := ⟨13790293109, 13793694761, 45013792434, 45025437444, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212604 := by decide +kernel

def plan : Schedule 13790293109 13793694761 45013792434 45025437444 :=
  .leaf slice bounds.1

end Direct300.S3867
