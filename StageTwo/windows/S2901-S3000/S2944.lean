import Direct300.Schedule

namespace Direct300.S2944

def slice : Slice := ⟨10632285309, 10635728587, 34265448731, 34277093741, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215205 := by decide +kernel

def plan : Schedule 10632285309 10635728587 34265448731 34277093741 :=
  .leaf slice bounds.1

end Direct300.S2944
