import Direct300.Schedule

namespace Direct300.S6997

def slice : Slice := ⟨24285687845, 24289001999, 81459888326, 81471532275, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207135 := by decide +kernel

def plan : Schedule 24285687845 24289001999 81459888326 81471532275 :=
  .leaf slice bounds.1

end Direct300.S6997
