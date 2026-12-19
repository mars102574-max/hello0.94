import Direct300.Schedule

namespace Direct300.S9062

def slice : Slice := ⟨31089807299, 31093084785, 105504643848, 105516287798, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204843 := by decide +kernel

def plan : Schedule 31089807299 31093084785 105504643848 105516287798 :=
  .leaf slice bounds.1

end Direct300.S9062
