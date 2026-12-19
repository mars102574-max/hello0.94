import Direct300.Schedule

namespace Direct300.S5075

def slice : Slice := ⟨17873612713, 17876973535, 59080217570, 59091861519, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210052 := by decide +kernel

def plan : Schedule 17873612713 17876973535 59080217570 59091861519 :=
  .leaf slice bounds.1

end Direct300.S5075
