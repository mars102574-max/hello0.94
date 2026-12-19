import Direct300.Schedule

namespace Direct300.S3476

def slice : Slice := ⟨12457142214, 12460560019, 40460593748, 40472238758, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213613 := by decide +kernel

def plan : Schedule 12457142214 12460560019 40460593748 40472238758 :=
  .leaf slice bounds.1

end Direct300.S3476
