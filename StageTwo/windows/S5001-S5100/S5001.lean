import Direct300.Schedule

namespace Direct300.S5001

def slice : Slice := ⟨17624830896, 17628193883, 58218565312, 58230209261, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210187 := by decide +kernel

def plan : Schedule 17624830896 17628193883 58218565312 58230209261 :=
  .leaf slice bounds.1

end Direct300.S5001
