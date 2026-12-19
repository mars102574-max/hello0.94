import Direct300.Schedule

namespace Direct300.S5055

def slice : Slice := ⟨17806390166, 17809751570, 58847338580, 58858982530, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210088 := by decide +kernel

def plan : Schedule 17806390166 17809751570 58847338580 58858982530 :=
  .leaf slice bounds.1

end Direct300.S5055
