import Direct300.Schedule

namespace Direct300.S4652

def slice : Slice := ⟨16449299711, 16452673402, 54154826970, 54166470920, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210856 := by decide +kernel

def plan : Schedule 16449299711 16452673402 54154826970 54166470920 :=
  .leaf slice bounds.1

end Direct300.S4652
