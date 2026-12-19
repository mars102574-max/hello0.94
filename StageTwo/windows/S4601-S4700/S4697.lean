import Direct300.Schedule

namespace Direct300.S4697

def slice : Slice := ⟨16601084310, 16604456573, 54678804692, 54690448643, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210767 := by decide +kernel

def plan : Schedule 16601084310 16604456573 54678804692 54690448643 :=
  .leaf slice bounds.1

end Direct300.S4697
