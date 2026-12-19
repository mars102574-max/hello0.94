import Direct300.Schedule

namespace Direct300.S5843

def slice : Slice := ⟨20446608874, 20449949061, 68022770713, 68034414659, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 208762 := by decide +kernel

def plan : Schedule 20446608874 20449949061 68022770713 68034414659 :=
  .leaf slice bounds.1

end Direct300.S5843
