import Direct300.Schedule

namespace Direct300.S3475

def slice : Slice := ⟨12453724365, 12457142214, 40448948738, 40460593748, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213616 := by decide +kernel

def plan : Schedule 12453724365 12457142214 40448948738 40460593748 :=
  .leaf slice bounds.1

end Direct300.S3475
