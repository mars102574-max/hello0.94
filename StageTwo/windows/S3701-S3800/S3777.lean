import Direct300.Schedule

namespace Direct300.S3777

def slice : Slice := ⟨13483983346, 13487388554, 43965741585, 43977386597, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 212826 := by decide +kernel

def plan : Schedule 13483983346 13487388554 43965741585 43977386597 :=
  .leaf slice bounds.1

end Direct300.S3777
