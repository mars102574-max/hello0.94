import Direct300.Schedule

namespace Direct300.S9006

def slice : Slice := ⟨30906243336, 30909521692, 104852582681, 104864226633, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204898 := by decide +kernel

def plan : Schedule 30906243336 30909521692 104852582681 104864226633 :=
  .leaf slice bounds.1

end Direct300.S9006
