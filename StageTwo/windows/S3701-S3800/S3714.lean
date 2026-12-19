import Direct300.Schedule

namespace Direct300.S3714

def slice : Slice := ⟨13269374109, 13272781860, 43232105993, 43243751000, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 212985 := by decide +kernel

def plan : Schedule 13269374109 13272781860 43232105993 43243751000 :=
  .leaf slice bounds.1

end Direct300.S3714
