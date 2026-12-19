import Direct300.Schedule

namespace Direct300.S3964

def slice : Slice := ⟨14120073350, 14123471269, 46143358350, 46155003359, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212370 := by decide +kernel

def plan : Schedule 14120073350 14123471269 46143358350 46155003359 :=
  .leaf slice bounds.1

end Direct300.S3964
