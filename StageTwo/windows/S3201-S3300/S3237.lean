import Direct300.Schedule

namespace Direct300.S3237

def slice : Slice := ⟨11638998204, 11642426887, 37677436496, 37689081504, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214293 := by decide +kernel

def plan : Schedule 11638998204 11642426887 37677436496 37689081504 :=
  .leaf slice bounds.1

end Direct300.S3237
