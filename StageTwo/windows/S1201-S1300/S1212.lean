import Direct300.Schedule

namespace Direct300.S1212

def slice : Slice := ⟨4564570523, 4568156455, 14096292403, 14107937411, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 224121 := by decide +kernel

def plan : Schedule 4564570523 4568156455 14096292403 14107937411 :=
  .leaf slice bounds.1

end Direct300.S1212
