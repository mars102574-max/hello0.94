import Direct300.Schedule

namespace Direct300.S8671

def slice : Slice := ⟨29807105276, 29810388960, 100951859631, 100963503582, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205231 := by decide +kernel

def plan : Schedule 29807105276 29810388960 100951859631 100963503582 :=
  .leaf slice bounds.1

end Direct300.S8671
