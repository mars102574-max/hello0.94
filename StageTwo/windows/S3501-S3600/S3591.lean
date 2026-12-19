import Direct300.Schedule

namespace Direct300.S3591

def slice : Slice := ⟨12849906057, 12853318913, 41799769834, 41811414840, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 213304 := by decide +kernel

def plan : Schedule 12849906057 12853318913 41799769834 41811414840 :=
  .leaf slice bounds.1

end Direct300.S3591
