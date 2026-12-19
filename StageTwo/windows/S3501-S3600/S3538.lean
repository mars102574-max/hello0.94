import Direct300.Schedule

namespace Direct300.S3538

def slice : Slice := ⟨12668963823, 12672378939, 41182584331, 41194229343, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213445 := by decide +kernel

def plan : Schedule 12668963823 12672378939 41182584331 41194229343 :=
  .leaf slice bounds.1

end Direct300.S3538
