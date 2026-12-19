import Direct300.Schedule

namespace Direct300.S3110

def slice : Slice := ⟨11203165153, 11206599978, 36198520299, 36210165307, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214677 := by decide +kernel

def plan : Schedule 11203165153 11206599978 36198520299 36210165307 :=
  .leaf slice bounds.1

end Direct300.S3110
