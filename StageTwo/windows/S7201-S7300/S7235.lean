import Direct300.Schedule

namespace Direct300.S7235

def slice : Slice := ⟨25073885713, 25077195079, 84231148285, 84242792235, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206836 := by decide +kernel

def plan : Schedule 25073885713 25077195079 84231148285 84242792235 :=
  .leaf slice bounds.1

end Direct300.S7235
