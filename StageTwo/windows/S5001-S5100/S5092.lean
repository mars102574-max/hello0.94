import Direct300.Schedule

namespace Direct300.S5092

def slice : Slice := ⟨17930742745, 17934103075, 59278164707, 59289808659, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210021 := by decide +kernel

def plan : Schedule 17930742745 17934103075 59278164707 59289808659 :=
  .leaf slice bounds.1

end Direct300.S5092
