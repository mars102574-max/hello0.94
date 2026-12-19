import Direct300.Schedule

namespace Direct300.S3290

def slice : Slice := ⟨11820653592, 11824079789, 38294621996, 38306267004, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214138 := by decide +kernel

def plan : Schedule 11820653592 11824079789 38294621996 38306267004 :=
  .leaf slice bounds.1

end Direct300.S3290
