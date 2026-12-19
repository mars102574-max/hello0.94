import Direct300.Schedule

namespace Direct300.S3537

def slice : Slice := ⟨12665548665, 12668963823, 41170939323, 41182584331, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213448 := by decide +kernel

def plan : Schedule 12665548665 12668963823 41170939323 41182584331 :=
  .leaf slice bounds.1

end Direct300.S3537
