import Direct300.Schedule

namespace Direct300.S3411

def slice : Slice := ⟨12234890304, 12238310985, 39703668136, 39715313146, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213793 := by decide +kernel

def plan : Schedule 12234890304 12238310985 39703668136 39715313146 :=
  .leaf slice bounds.1

end Direct300.S3411
