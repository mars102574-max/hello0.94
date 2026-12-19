import Direct300.Schedule

namespace Direct300.S5563

def slice : Slice := ⟨19510358893, 19513706243, 64762464879, 64774108828, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209210 := by decide +kernel

def plan : Schedule 19510358893 19513706243 64762464879 64774108828 :=
  .leaf slice bounds.1

end Direct300.S5563
