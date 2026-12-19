import Direct300.Schedule

namespace Direct300.S4265

def slice : Slice := ⟨15141177963, 15144564901, 49648506188, 49660151197, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211684 := by decide +kernel

def plan : Schedule 15141177963 15144564901 49648506188 49660151197 :=
  .leaf slice bounds.1

end Direct300.S4265
