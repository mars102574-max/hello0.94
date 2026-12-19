import Direct300.Schedule

namespace Direct300.S3848

def slice : Slice := ⟨13725654300, 13729056695, 44792537257, 44804182268, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212650 := by decide +kernel

def plan : Schedule 13725654300 13729056695 44792537257 44804182268 :=
  .leaf slice bounds.1

end Direct300.S3848
