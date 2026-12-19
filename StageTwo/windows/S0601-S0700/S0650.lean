import Direct300.Schedule

namespace Direct300.S0650

def slice : Slice := ⟨2524724708, 2528413628, 7558890761, 7570522728, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 230558 := by decide +kernel

def plan : Schedule 2524724708 2528413628 7558890761 7570522728 :=
  .leaf slice bounds.1

end Direct300.S0650
