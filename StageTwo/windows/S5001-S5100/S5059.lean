import Direct300.Schedule

namespace Direct300.S5059

def slice : Slice := ⟨17819835607, 17823196894, 58893914379, 58905558327, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210081 := by decide +kernel

def plan : Schedule 17819835607 17823196894 58893914379 58905558327 :=
  .leaf slice bounds.1

end Direct300.S5059
