import Direct300.Schedule

namespace Direct300.S4270

def slice : Slice := ⟨15158112303, 15161499067, 49706731233, 49718376246, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 211673 := by decide +kernel

def plan : Schedule 15158112303 15161499067 49706731233 49718376246 :=
  .leaf slice bounds.1

end Direct300.S4270
