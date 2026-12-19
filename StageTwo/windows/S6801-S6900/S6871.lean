import Direct300.Schedule

namespace Direct300.S6871

def slice : Slice := ⟨23867939442, 23871256203, 79992750701, 80004394651, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207298 := by decide +kernel

def plan : Schedule 23867939442 23871256203 79992750701 80004394651 :=
  .leaf slice bounds.1

end Direct300.S6871
