import Direct300.Schedule

namespace Direct300.S3218

def slice : Slice := ⟨11573844208, 11577273793, 37456181317, 37467826325, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214350 := by decide +kernel

def plan : Schedule 11573844208 11577273793 37456181317 37467826325 :=
  .leaf slice bounds.1

end Direct300.S3218
