import Direct300.Schedule

namespace Direct300.S3483

def slice : Slice := ⟨12481065929, 12484483428, 40542108814, 40553753825, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213594 := by decide +kernel

def plan : Schedule 12481065929 12484483428 40542108814 40553753825 :=
  .leaf slice bounds.1

end Direct300.S3483
