import Direct300.Schedule

namespace Direct300.S5747

def slice : Slice := ⟨20125834173, 20129176773, 66904951571, 66916595518, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208913 := by decide +kernel

def plan : Schedule 20125834173 20129176773 66904951571 66916595518 :=
  .leaf slice bounds.1

end Direct300.S5747
