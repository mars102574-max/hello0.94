import Direct300.Schedule

namespace Direct300.S3339

def slice : Slice := ⟨11988482870, 11991906808, 38865227455, 38876872467, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213997 := by decide +kernel

def plan : Schedule 11988482870 11991906808 38865227455 38876872467 :=
  .leaf slice bounds.1

end Direct300.S3339
