import Direct300.Schedule

namespace Direct300.S3453

def slice : Slice := ⟨12378520584, 12381939400, 40192758532, 40204403542, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213676 := by decide +kernel

def plan : Schedule 12378520584 12381939400 40192758532 40204403542 :=
  .leaf slice bounds.1

end Direct300.S3453
