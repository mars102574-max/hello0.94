import Direct300.Schedule

namespace Direct300.S3892

def slice : Slice := ⟨13875322730, 13878723410, 45304917669, 45316562679, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212543 := by decide +kernel

def plan : Schedule 13875322730 13878723410 45304917669 45316562679 :=
  .leaf slice bounds.1

end Direct300.S3892
