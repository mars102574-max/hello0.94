import Direct300.Schedule

namespace Direct300.S6063

def slice : Slice := ⟨21180858085, 21184192901, 70584439583, 70596083529, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 208426 := by decide +kernel

def plan : Schedule 21180858085 21184192901 70584439583 70596083529 :=
  .leaf slice bounds.1

end Direct300.S6063
