import Direct300.Schedule

namespace Direct300.S0045

def slice : Slice := ⟨199291917, 203543760, 516132895, 527828331, 11695436⟩

theorem bounds : slice.Valid ∧ slice.pages = 265741 := by decide +kernel

def plan : Schedule 199291917 203543760 516132895 527828331 :=
  .leaf slice bounds.1

end Direct300.S0045
