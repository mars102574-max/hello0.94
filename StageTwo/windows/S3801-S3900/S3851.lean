import Direct300.Schedule

namespace Direct300.S3851

def slice : Slice := ⟨13735861367, 13739263644, 44827472285, 44839117293, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212643 := by decide +kernel

def plan : Schedule 13735861367 13739263644 44827472285 44839117293 :=
  .leaf slice bounds.1

end Direct300.S3851
