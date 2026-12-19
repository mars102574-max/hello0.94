import Direct300.Schedule

namespace Direct300.S5031

def slice : Slice := ⟨17725707712, 17729069817, 58567883794, 58579527743, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210132 := by decide +kernel

def plan : Schedule 17725707712 17729069817 58567883794 58579527743 :=
  .leaf slice bounds.1

end Direct300.S5031
