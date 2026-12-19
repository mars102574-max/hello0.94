import Direct300.Schedule

namespace Direct300.S3963

def slice : Slice := ⟨14116675393, 14120073350, 46131713340, 46143358350, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212373 := by decide +kernel

def plan : Schedule 14116675393 14120073350 46131713340 46143358350 :=
  .leaf slice bounds.1

end Direct300.S3963
