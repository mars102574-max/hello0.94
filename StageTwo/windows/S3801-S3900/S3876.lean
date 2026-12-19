import Direct300.Schedule

namespace Direct300.S3876

def slice : Slice := ⟨13820906573, 13824307874, 45118597521, 45130242529, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212582 := by decide +kernel

def plan : Schedule 13820906573 13824307874 45118597521 45130242529 :=
  .leaf slice bounds.1

end Direct300.S3876
