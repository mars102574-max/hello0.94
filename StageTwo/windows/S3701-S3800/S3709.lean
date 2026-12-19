import Direct300.Schedule

namespace Direct300.S3709

def slice : Slice := ⟨13252334739, 13255742695, 43173880945, 43185525956, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212998 := by decide +kernel

def plan : Schedule 13252334739 13255742695 43173880945 43185525956 :=
  .leaf slice bounds.1

end Direct300.S3709
