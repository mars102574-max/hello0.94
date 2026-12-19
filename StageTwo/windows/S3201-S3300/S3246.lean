import Direct300.Schedule

namespace Direct300.S3246

def slice : Slice := ⟨11669854652, 11673282910, 37782241579, 37793886587, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214267 := by decide +kernel

def plan : Schedule 11669854652 11673282910 37782241579 37793886587 :=
  .leaf slice bounds.1

end Direct300.S3246
