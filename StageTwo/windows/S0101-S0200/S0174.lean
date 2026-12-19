import Direct300.Schedule

namespace Direct300.S0174

def slice : Slice := ⟨721349502, 725292601, 2015856637, 2027505152, 11648515⟩

theorem bounds : slice.Valid ∧ slice.pages = 246444 := by decide +kernel

def plan : Schedule 721349502 725292601 2015856637 2027505152 :=
  .leaf slice bounds.1

end Direct300.S0174
