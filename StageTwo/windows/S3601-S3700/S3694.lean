import Direct300.Schedule

namespace Direct300.S3694

def slice : Slice := ⟨13201210501, 13204619070, 42999205803, 43010850812, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213036 := by decide +kernel

def plan : Schedule 13201210501 13204619070 42999205803 43010850812 :=
  .leaf slice bounds.1

end Direct300.S3694
