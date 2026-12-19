import Direct300.Schedule

namespace Direct300.S4503

def slice : Slice := ⟨15946259073, 15949637601, 52419878510, 52431522456, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 211158 := by decide +kernel

def plan : Schedule 15946259073 15949637601 52419878510 52431522456 :=
  .leaf slice bounds.1

end Direct300.S4503
