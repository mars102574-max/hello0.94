import Direct300.Schedule

namespace Direct300.S0451

def slice : Slice := ⟨1784494069, 1788248689, 5244128805, 5255760777, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 234664 := by decide +kernel

def plan : Schedule 1784494069 1788248689 5244128805 5255760777 :=
  .leaf slice bounds.1

end Direct300.S0451
