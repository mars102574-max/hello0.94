import Direct300.Schedule

namespace Direct300.S9390

def slice : Slice := ⟨32164003250, 32167275756, 109323859254, 109335503203, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204532 := by decide +kernel

def plan : Schedule 32164003250 32167275756 109323859254 109335503203 :=
  .leaf slice bounds.1

end Direct300.S9390
