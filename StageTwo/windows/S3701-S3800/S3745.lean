import Direct300.Schedule

namespace Direct300.S3745

def slice : Slice := ⟨13374995513, 13378402007, 43593101283, 43604746293, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212906 := by decide +kernel

def plan : Schedule 13374995513 13378402007 43593101283 43604746293 :=
  .leaf slice bounds.1

end Direct300.S3745
