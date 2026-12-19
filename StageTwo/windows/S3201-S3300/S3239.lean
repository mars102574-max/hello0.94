import Direct300.Schedule

namespace Direct300.S3239

def slice : Slice := ⟨11645855523, 11649284112, 37700726513, 37712371524, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214287 := by decide +kernel

def plan : Schedule 11645855523 11649284112 37700726513 37712371524 :=
  .leaf slice bounds.1

end Direct300.S3239
