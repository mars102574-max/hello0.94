import Direct300.Schedule

namespace Direct300.S3173

def slice : Slice := ⟨11419463313, 11422895058, 36932155892, 36943800900, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214485 := by decide +kernel

def plan : Schedule 11419463313 11422895058 36932155892 36943800900 :=
  .leaf slice bounds.1

end Direct300.S3173
