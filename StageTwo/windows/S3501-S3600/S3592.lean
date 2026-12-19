import Direct300.Schedule

namespace Direct300.S3592

def slice : Slice := ⟨12853318913, 12856731728, 41811414840, 41823059852, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213301 := by decide +kernel

def plan : Schedule 12853318913 12856731728 41811414840 41823059852 :=
  .leaf slice bounds.1

end Direct300.S3592
