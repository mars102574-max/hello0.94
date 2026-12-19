import Direct300.Schedule

namespace Direct300.S3659

def slice : Slice := ⟨13081884666, 13085294678, 42591630472, 42603275483, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213126 := by decide +kernel

def plan : Schedule 13081884666 13085294678 42591630472 42603275483 :=
  .leaf slice bounds.1

end Direct300.S3659
