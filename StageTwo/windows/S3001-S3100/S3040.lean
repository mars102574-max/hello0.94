import Direct300.Schedule

namespace Direct300.S3040

def slice : Slice := ⟨10962603520, 10966041849, 35383369636, 35395014648, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214896 := by decide +kernel

def plan : Schedule 10962603520 10966041849 35383369636 35395014648 :=
  .leaf slice bounds.1

end Direct300.S3040
