import Direct300.Schedule

namespace Direct300.S7763

def slice : Slice := ⟨26818552251, 26821851579, 90379153571, 90390797521, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206208 := by decide +kernel

def plan : Schedule 26818552251 26821851579 90379153571 90390797521 :=
  .leaf slice bounds.1

end Direct300.S7763
