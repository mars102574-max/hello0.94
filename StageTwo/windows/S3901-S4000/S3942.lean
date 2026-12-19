import Direct300.Schedule

namespace Direct300.S3942

def slice : Slice := ⟨14045309506, 14048708262, 45887168144, 45898813150, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 212423 := by decide +kernel

def plan : Schedule 14045309506 14048708262 45887168144 45898813150 :=
  .leaf slice bounds.1

end Direct300.S3942
