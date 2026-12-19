import Direct300.Schedule

namespace Direct300.S3204

def slice : Slice := ⟨11525825002, 11529255256, 37293151183, 37304796192, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214391 := by decide +kernel

def plan : Schedule 11525825002 11529255256 37293151183 37304796192 :=
  .leaf slice bounds.1

end Direct300.S3204
