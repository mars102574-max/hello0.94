import Direct300.Schedule

namespace Direct300.S4696

def slice : Slice := ⟨16597712016, 16601084310, 54667160742, 54678804692, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210769 := by decide +kernel

def plan : Schedule 16597712016 16601084310 54667160742 54678804692 :=
  .leaf slice bounds.1

end Direct300.S4696
