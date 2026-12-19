import Direct300.Schedule

namespace Direct300.S3238

def slice : Slice := ⟨11642426887, 11645855523, 37689081504, 37700726513, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214290 := by decide +kernel

def plan : Schedule 11642426887 11645855523 37689081504 37700726513 :=
  .leaf slice bounds.1

end Direct300.S3238
