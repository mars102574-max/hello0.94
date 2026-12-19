import Direct300.Schedule

namespace Direct300.S5886

def slice : Slice := ⟨20590214511, 20593553631, 68523460538, 68535104484, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 208695 := by decide +kernel

def plan : Schedule 20590214511 20593553631 68523460538 68535104484 :=
  .leaf slice bounds.1

end Direct300.S5886
