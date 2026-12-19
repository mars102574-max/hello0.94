import Direct300.Schedule

namespace Direct300.S7805

def slice : Slice := ⟨26957108293, 26960406854, 90868199445, 90879843394, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206161 := by decide +kernel

def plan : Schedule 26957108293 26960406854 90868199445 90879843394 :=
  .leaf slice bounds.1

end Direct300.S7805
