import Direct300.Schedule

namespace Direct300.S0791

def slice : Slice := ⟨3042369448, 3046023990, 9198998477, 9210630446, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 228409 := by decide +kernel

def plan : Schedule 3042369448 3046023990 9198998477 9210630446 :=
  .leaf slice bounds.1

end Direct300.S0791
