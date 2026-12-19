import Direct300.Schedule

namespace Direct300.S3713

def slice : Slice := ⟨13265966316, 13269374109, 43220460981, 43232105993, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 212988 := by decide +kernel

def plan : Schedule 13265966316 13269374109 43220460981 43232105993 :=
  .leaf slice bounds.1

end Direct300.S3713
