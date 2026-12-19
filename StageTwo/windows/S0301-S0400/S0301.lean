import Direct300.Schedule

namespace Direct300.S0301

def slice : Slice := ⟨1215086029, 1218925482, 3496475400, 3508135665, 11660265⟩

theorem bounds : slice.Valid ∧ slice.pages = 239966 := by decide +kernel

def plan : Schedule 1215086029 1218925482 3496475400 3508135665 :=
  .leaf slice bounds.1

end Direct300.S0301
