import Direct300.Schedule

namespace Direct300.S1473

def slice : Slice := ⟨5496146044, 5499699643, 17135639864, 17147284872, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 222100 := by decide +kernel

def plan : Schedule 5496146044 5499699643 17135639864 17147284872 :=
  .leaf slice bounds.1

end Direct300.S1473
