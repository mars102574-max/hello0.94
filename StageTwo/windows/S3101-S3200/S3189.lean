import Direct300.Schedule

namespace Direct300.S3189

def slice : Slice := ⟨11474365442, 11477796416, 37118476041, 37130121052, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214436 := by decide +kernel

def plan : Schedule 11474365442 11477796416 37118476041 37130121052 :=
  .leaf slice bounds.1

end Direct300.S3189
