import Direct300.Schedule

namespace Direct300.S3086

def slice : Slice := ⟨11120714472, 11124150488, 35919040073, 35930685079, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 214751 := by decide +kernel

def plan : Schedule 11120714472 11124150488 35919040073 35930685079 :=
  .leaf slice bounds.1

end Direct300.S3086
