import Direct300.Schedule

namespace Direct300.S2815

def slice : Slice := ⟨10187655297, 10191105510, 32763242515, 32774887524, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215639 := by decide +kernel

def plan : Schedule 10187655297 10191105510 32763242515 32774887524 :=
  .leaf slice bounds.1

end Direct300.S2815
