import Direct300.Schedule

namespace Direct300.S3658

def slice : Slice := ⟨13078474614, 13081884666, 42579985465, 42591630472, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213129 := by decide +kernel

def plan : Schedule 13078474614 13081884666 42579985465 42591630472 :=
  .leaf slice bounds.1

end Direct300.S3658
