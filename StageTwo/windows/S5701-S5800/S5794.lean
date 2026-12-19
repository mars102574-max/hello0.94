import Direct300.Schedule

namespace Direct300.S5794

def slice : Slice := ⟨20282909067, 20286250481, 67452217192, 67463861142, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208839 := by decide +kernel

def plan : Schedule 20282909067 20286250481 67452217192 67463861142 :=
  .leaf slice bounds.1

end Direct300.S5794
