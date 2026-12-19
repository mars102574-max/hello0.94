import Direct300.Schedule

namespace Direct300.S9342

def slice : Slice := ⟨32006905401, 32010178624, 108764949681, 108776593631, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204577 := by decide +kernel

def plan : Schedule 32006905401 32010178624 108764949681 108776593631 :=
  .leaf slice bounds.1

end Direct300.S9342
