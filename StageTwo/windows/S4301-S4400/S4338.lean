import Direct300.Schedule

namespace Direct300.S4338

def slice : Slice := ⟨15388332864, 15391717266, 50498591875, 50510236884, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211526 := by decide +kernel

def plan : Schedule 15388332864 15391717266 50498591875 50510236884 :=
  .leaf slice bounds.1

end Direct300.S4338
