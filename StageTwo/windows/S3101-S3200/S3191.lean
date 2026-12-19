import Direct300.Schedule

namespace Direct300.S3191

def slice : Slice := ⟨11481227341, 11484658219, 37141766060, 37153411072, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214430 := by decide +kernel

def plan : Schedule 11481227341 11484658219 37141766060 37153411072 :=
  .leaf slice bounds.1

end Direct300.S3191
