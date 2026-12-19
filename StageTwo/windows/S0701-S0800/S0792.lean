import Direct300.Schedule

namespace Direct300.S0792

def slice : Slice := ⟨3046023990, 3049678313, 9210630446, 9222262417, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 228396 := by decide +kernel

def plan : Schedule 3046023990 3049678313 9210630446 9222262417 :=
  .leaf slice bounds.1

end Direct300.S0792
