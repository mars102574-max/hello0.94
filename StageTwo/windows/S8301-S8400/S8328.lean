import Direct300.Schedule

namespace Direct300.S8328

def slice : Slice := ⟨28679830061, 28683119435, 96957984987, 96969628933, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 205586 := by decide +kernel

def plan : Schedule 28679830061 28683119435 96957984987 96969628933 :=
  .leaf slice bounds.1

end Direct300.S8328
