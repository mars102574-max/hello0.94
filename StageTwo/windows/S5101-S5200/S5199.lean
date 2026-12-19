import Direct300.Schedule

namespace Direct300.S5199

def slice : Slice := ⟨18290135217, 18293492487, 60524067293, 60535711244, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209830 := by decide +kernel

def plan : Schedule 18290135217 18293492487 60524067293 60535711244 :=
  .leaf slice bounds.1

end Direct300.S5199
