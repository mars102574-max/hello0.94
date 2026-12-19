import Direct300.Schedule

namespace Direct300.S3005

def slice : Slice := ⟨10842229966, 10845670079, 34975794309, 34987439319, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215008 := by decide +kernel

def plan : Schedule 10842229966 10845670079 34975794309 34987439319 :=
  .leaf slice bounds.1

end Direct300.S3005
