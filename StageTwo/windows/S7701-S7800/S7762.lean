import Direct300.Schedule

namespace Direct300.S7762

def slice : Slice := ⟨26815252905, 26818552251, 90367509622, 90379153571, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206210 := by decide +kernel

def plan : Schedule 26815252905 26818552251 90367509622 90379153571 :=
  .leaf slice bounds.1

end Direct300.S7762
