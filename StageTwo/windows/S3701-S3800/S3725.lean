import Direct300.Schedule

namespace Direct300.S3725

def slice : Slice := ⟨13306857137, 13310264441, 43360201095, 43371846105, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212957 := by decide +kernel

def plan : Schedule 13306857137 13310264441 43360201095 43371846105 :=
  .leaf slice bounds.1

end Direct300.S3725
