import Direct300.Schedule

namespace Direct300.S4746

def slice : Slice := ⟨16766288176, 16769658900, 55249358213, 55261002162, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210671 := by decide +kernel

def plan : Schedule 16766288176 16769658900 55249358213 55261002162 :=
  .leaf slice bounds.1

end Direct300.S4746
