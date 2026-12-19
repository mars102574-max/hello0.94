import Direct300.Schedule

namespace Direct300.S6676

def slice : Slice := ⟨23220767629, 23224088528, 77722180566, 77733824515, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207557 := by decide +kernel

def plan : Schedule 23220767629 23224088528 77722180566 77733824515 :=
  .leaf slice bounds.1

end Direct300.S6676
