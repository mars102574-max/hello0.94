import Direct300.Schedule

namespace Direct300.S4269

def slice : Slice := ⟨15154725505, 15158112303, 49695086224, 49706731233, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211675 := by decide +kernel

def plan : Schedule 15154725505 15158112303 49695086224 49706731233 :=
  .leaf slice bounds.1

end Direct300.S4269
