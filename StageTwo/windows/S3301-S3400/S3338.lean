import Direct300.Schedule

namespace Direct300.S3338

def slice : Slice := ⟨11985058887, 11988482870, 38853582445, 38865227455, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213999 := by decide +kernel

def plan : Schedule 11985058887 11988482870 38853582445 38865227455 :=
  .leaf slice bounds.1

end Direct300.S3338
