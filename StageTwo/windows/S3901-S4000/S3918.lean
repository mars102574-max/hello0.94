import Direct300.Schedule

namespace Direct300.S3918

def slice : Slice := ⟨13963727855, 13967127532, 45607687916, 45619332926, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212480 := by decide +kernel

def plan : Schedule 13963727855 13967127532 45607687916 45619332926 :=
  .leaf slice bounds.1

end Direct300.S3918
