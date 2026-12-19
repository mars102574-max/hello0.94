import Direct300.Schedule

namespace Direct300.S3084

def slice : Slice := ⟨11113842289, 11117278405, 35895750053, 35907395061, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214758 := by decide +kernel

def plan : Schedule 11113842289 11117278405 35895750053 35907395061 :=
  .leaf slice bounds.1

end Direct300.S3084
