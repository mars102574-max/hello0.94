import Direct300.Schedule

namespace Direct300.S3805

def slice : Slice := ⟨13579314068, 13582718160, 44291801850, 44303446861, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212756 := by decide +kernel

def plan : Schedule 13579314068 13582718160 44291801850 44303446861 :=
  .leaf slice bounds.1

end Direct300.S3805
