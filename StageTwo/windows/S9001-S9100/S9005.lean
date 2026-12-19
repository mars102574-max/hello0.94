import Direct300.Schedule

namespace Direct300.S9005

def slice : Slice := ⟨30902964965, 30906243336, 104840938732, 104852582681, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204899 := by decide +kernel

def plan : Schedule 30902964965 30906243336 104840938732 104852582681 :=
  .leaf slice bounds.1

end Direct300.S9005
