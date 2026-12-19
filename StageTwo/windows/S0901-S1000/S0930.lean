import Direct300.Schedule

namespace Direct300.S0930

def slice : Slice := ⟨3548369748, 3551996407, 10815842252, 10827474224, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 226667 := by decide +kernel

def plan : Schedule 3548369748 3551996407 10815842252 10827474224 :=
  .leaf slice bounds.1

end Direct300.S0930
