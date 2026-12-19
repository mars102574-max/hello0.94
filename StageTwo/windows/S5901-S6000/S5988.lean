import Direct300.Schedule

namespace Direct300.S5988

def slice : Slice := ⟨20930678328, 20934014951, 69711143376, 69722787323, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208539 := by decide +kernel

def plan : Schedule 20930678328 20934014951 69711143376 69722787323 :=
  .leaf slice bounds.1

end Direct300.S5988
