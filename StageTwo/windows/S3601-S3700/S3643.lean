import Direct300.Schedule

namespace Direct300.S3643

def slice : Slice := ⟨13027318843, 13030729518, 42405310324, 42416955332, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213168 := by decide +kernel

def plan : Schedule 13027318843 13030729518 42405310324 42416955332 :=
  .leaf slice bounds.1

end Direct300.S3643
