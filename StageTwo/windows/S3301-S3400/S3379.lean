import Direct300.Schedule

namespace Direct300.S3379

def slice : Slice := ⟨12125404825, 12128826944, 39331027834, 39342672844, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213883 := by decide +kernel

def plan : Schedule 12125404825 12128826944 39331027834 39342672844 :=
  .leaf slice bounds.1

end Direct300.S3379
