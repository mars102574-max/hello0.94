import Direct300.Schedule

namespace Direct300.S3653

def slice : Slice := ⟨13061423728, 13064833988, 42521760417, 42533405426, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213142 := by decide +kernel

def plan : Schedule 13061423728 13064833988 42521760417 42533405426 :=
  .leaf slice bounds.1

end Direct300.S3653
