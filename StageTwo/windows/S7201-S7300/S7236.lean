import Direct300.Schedule

namespace Direct300.S7236

def slice : Slice := ⟨25077195079, 25080504426, 84242792235, 84254436185, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206835 := by decide +kernel

def plan : Schedule 25077195079 25080504426 84242792235 84254436185 :=
  .leaf slice bounds.1

end Direct300.S7236
