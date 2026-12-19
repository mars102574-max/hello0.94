import Direct300.Schedule

namespace Direct300.S5545

def slice : Slice := ⟨19450102091, 19453449915, 64552873789, 64564517738, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209239 := by decide +kernel

def plan : Schedule 19450102091 19453449915 64552873789 64564517738 :=
  .leaf slice bounds.1

end Direct300.S5545
