import Direct300.Schedule

namespace Direct300.S4268

def slice : Slice := ⟨15151338672, 15154725505, 49683441215, 49695086224, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211678 := by decide +kernel

def plan : Schedule 15151338672 15154725505 49683441215 49695086224 :=
  .leaf slice bounds.1

end Direct300.S4268
