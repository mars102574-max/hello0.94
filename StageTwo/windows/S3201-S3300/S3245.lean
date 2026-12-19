import Direct300.Schedule

namespace Direct300.S3245

def slice : Slice := ⟨11666426347, 11669854652, 37770596570, 37782241579, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214270 := by decide +kernel

def plan : Schedule 11666426347 11669854652 37770596570 37782241579 :=
  .leaf slice bounds.1

end Direct300.S3245
