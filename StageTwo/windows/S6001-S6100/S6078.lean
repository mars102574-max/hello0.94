import Direct300.Schedule

namespace Direct300.S6078

def slice : Slice := ⟨21230877823, 21234212281, 70759098822, 70770742771, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208404 := by decide +kernel

def plan : Schedule 21230877823 21234212281 70759098822 70770742771 :=
  .leaf slice bounds.1

end Direct300.S6078
