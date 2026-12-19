import Direct300.Schedule

namespace Direct300.S0917

def slice : Slice := ⟨3501206375, 3504835441, 10664626648, 10676258617, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 226817 := by decide +kernel

def plan : Schedule 3501206375 3504835441 10664626648 10676258617 :=
  .leaf slice bounds.1

end Direct300.S0917
