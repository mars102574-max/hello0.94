import Direct300.Schedule

namespace Direct300.S5868

def slice : Slice := ⟨20530106105, 20533445671, 68313869448, 68325513396, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208723 := by decide +kernel

def plan : Schedule 20530106105 20533445671 68313869448 68325513396 :=
  .leaf slice bounds.1

end Direct300.S5868
