import Direct300.Schedule

namespace Direct300.S1720

def slice : Slice := ⟨6370685744, 6374214048, 20011957191, 20023602202, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 220519 := by decide +kernel

def plan : Schedule 6370685744 6374214048 20011957191 20023602202 :=
  .leaf slice bounds.1

end Direct300.S1720
