import Direct300.Schedule

namespace Direct300.S3324

def slice : Slice := ⟨11937118312, 11940542937, 38690552317, 38702197325, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214040 := by decide +kernel

def plan : Schedule 11937118312 11940542937 38690552317 38702197325 :=
  .leaf slice bounds.1

end Direct300.S3324
