import Direct300.Schedule

namespace Direct300.S3305

def slice : Slice := ⟨11872041677, 11875467178, 38469297136, 38480942144, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214094 := by decide +kernel

def plan : Schedule 11872041677 11875467178 38469297136 38480942144 :=
  .leaf slice bounds.1

end Direct300.S3305
