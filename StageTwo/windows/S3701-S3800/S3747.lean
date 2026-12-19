import Direct300.Schedule

namespace Direct300.S3747

def slice : Slice := ⟨13381808461, 13385214874, 43616391304, 43628036313, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212901 := by decide +kernel

def plan : Schedule 13381808461 13385214874 43616391304 43628036313 :=
  .leaf slice bounds.1

end Direct300.S3747
