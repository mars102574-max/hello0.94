import Direct300.Schedule

namespace Direct300.S3792

def slice : Slice := ⟨13535057262, 13538461870, 44140416728, 44152061736, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212788 := by decide +kernel

def plan : Schedule 13535057262 13538461870 44140416728 44152061736 :=
  .leaf slice bounds.1

end Direct300.S3792
