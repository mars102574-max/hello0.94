import Direct300.Schedule

namespace Direct300.S1763

def slice : Slice := ⟨6522318497, 6525842804, 20512692598, 20524337606, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 220270 := by decide +kernel

def plan : Schedule 6522318497 6525842804 20512692598 20524337606 :=
  .leaf slice bounds.1

end Direct300.S1763
