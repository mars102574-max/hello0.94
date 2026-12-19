import Direct300.Schedule

namespace Direct300.S0098

def slice : Slice := ⟨416703219, 420873158, 1128110130, 1140066076, 11955946⟩

theorem bounds : slice.Valid ∧ slice.pages = 260622 := by decide +kernel

def plan : Schedule 416703219 420873158 1128110130 1140066076 :=
  .leaf slice bounds.1

end Direct300.S0098
