import Direct300.Schedule

namespace Direct300.S3670

def slice : Slice := ⟨13119392515, 13122802072, 42719725576, 42731370588, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213098 := by decide +kernel

def plan : Schedule 13119392515 13122802072 42719725576 42731370588 :=
  .leaf slice bounds.1

end Direct300.S3670
