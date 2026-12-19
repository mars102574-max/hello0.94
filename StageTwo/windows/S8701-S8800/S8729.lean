import Direct300.Schedule

namespace Direct300.S8729

def slice : Slice := ⟨29997532140, 30000814885, 101627208698, 101638852647, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205172 := by decide +kernel

def plan : Schedule 29997532140 30000814885 101627208698 101638852647 :=
  .leaf slice bounds.1

end Direct300.S8729
