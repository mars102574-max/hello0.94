import Direct300.Schedule

namespace Direct300.S7723

def slice : Slice := ⟨26686564099, 26689864161, 89913395596, 89925039545, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206254 := by decide +kernel

def plan : Schedule 26686564099 26689864161 89913395596 89925039545 :=
  .leaf slice bounds.1

end Direct300.S7723
