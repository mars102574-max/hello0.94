import Direct300.Schedule

namespace Direct300.S3332

def slice : Slice := ⟨11964514027, 11967938285, 38783712389, 38795357399, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214017 := by decide +kernel

def plan : Schedule 11964514027 11967938285 38783712389 38795357399 :=
  .leaf slice bounds.1

end Direct300.S3332
