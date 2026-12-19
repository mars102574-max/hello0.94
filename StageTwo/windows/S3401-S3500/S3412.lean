import Direct300.Schedule

namespace Direct300.S3412

def slice : Slice := ⟨12238310985, 12241731621, 39715313146, 39726958155, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213790 := by decide +kernel

def plan : Schedule 12238310985 12241731621 39715313146 39726958155 :=
  .leaf slice bounds.1

end Direct300.S3412
