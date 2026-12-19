import Direct300.Schedule

namespace Direct300.S3693

def slice : Slice := ⟨13197801891, 13201210501, 42987560793, 42999205803, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213039 := by decide +kernel

def plan : Schedule 13197801891 13201210501 42987560793 42999205803 :=
  .leaf slice bounds.1

end Direct300.S3693
