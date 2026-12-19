import Direct300.Schedule

namespace Direct300.S3917

def slice : Slice := ⟨13960328140, 13963727855, 45596042906, 45607687916, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212483 := by decide +kernel

def plan : Schedule 13960328140 13963727855 45596042906 45607687916 :=
  .leaf slice bounds.1

end Direct300.S3917
