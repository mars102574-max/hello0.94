import Direct300.Schedule

namespace Direct300.S6708

def slice : Slice := ⟨23327025727, 23330345938, 78094786949, 78106430899, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207514 := by decide +kernel

def plan : Schedule 23327025727 23330345938 78094786949 78106430899 :=
  .leaf slice bounds.1

end Direct300.S6708
