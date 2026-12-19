import Direct300.Schedule

namespace Direct300.S3897

def slice : Slice := ⟨13892325744, 13895726230, 45363142718, 45374787726, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212531 := by decide +kernel

def plan : Schedule 13892325744 13895726230 45363142718 45374787726 :=
  .leaf slice bounds.1

end Direct300.S3897
