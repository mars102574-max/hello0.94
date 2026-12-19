import Direct300.Schedule

namespace Direct300.S6707

def slice : Slice := ⟨23323705494, 23327025727, 78083142998, 78094786949, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207515 := by decide +kernel

def plan : Schedule 23323705494 23327025727 78083142998 78094786949 :=
  .leaf slice bounds.1

end Direct300.S6707
