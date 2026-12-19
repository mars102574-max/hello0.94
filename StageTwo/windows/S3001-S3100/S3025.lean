import Direct300.Schedule

namespace Direct300.S3025

def slice : Slice := ⟨10911022501, 10914461592, 35208694495, 35220339507, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214944 := by decide +kernel

def plan : Schedule 10911022501 10914461592 35208694495 35220339507 :=
  .leaf slice bounds.1

end Direct300.S3025
