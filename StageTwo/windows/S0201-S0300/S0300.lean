import Direct300.Schedule

namespace Direct300.S0300

def slice : Slice := ⟨1211245940, 1215086029, 3484815136, 3496475400, 11660264⟩

theorem bounds : slice.Valid ∧ slice.pages = 240006 := by decide +kernel

def plan : Schedule 1211245940 1215086029 3484815136 3496475400 :=
  .leaf slice bounds.1

end Direct300.S0300
