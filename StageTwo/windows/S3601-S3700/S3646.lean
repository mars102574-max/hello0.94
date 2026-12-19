import Direct300.Schedule

namespace Direct300.S3646

def slice : Slice := ⟨13037550745, 13040961296, 42440245352, 42451890362, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213160 := by decide +kernel

def plan : Schedule 13037550745 13040961296 42440245352 42451890362 :=
  .leaf slice bounds.1

end Direct300.S3646
