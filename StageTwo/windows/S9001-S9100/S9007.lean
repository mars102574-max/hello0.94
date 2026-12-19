import Direct300.Schedule

namespace Direct300.S9007

def slice : Slice := ⟨30909521692, 30912800032, 104864226633, 104875870582, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204897 := by decide +kernel

def plan : Schedule 30909521692 30912800032 104864226633 104875870582 :=
  .leaf slice bounds.1

end Direct300.S9007
