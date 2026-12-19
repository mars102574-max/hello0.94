import Direct300.Schedule

namespace Direct300.S5544

def slice : Slice := ⟨19446754241, 19450102091, 64541229840, 64552873789, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209241 := by decide +kernel

def plan : Schedule 19446754241 19450102091 64541229840 64552873789 :=
  .leaf slice bounds.1

end Direct300.S5544
