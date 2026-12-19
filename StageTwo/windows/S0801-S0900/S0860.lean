import Direct300.Schedule

namespace Direct300.S0860

def slice : Slice := ⟨3294033720, 3297673804, 10001604382, 10013236348, 11631966⟩

theorem bounds : slice.Valid ∧ slice.pages = 227506 := by decide +kernel

def plan : Schedule 3294033720 3297673804 10001604382 10013236348 :=
  .leaf slice bounds.1

end Direct300.S0860
