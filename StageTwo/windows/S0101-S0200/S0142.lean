import Direct300.Schedule

namespace Direct300.S0142

def slice : Slice := ⟨594512257, 598496736, 1643104203, 1654752717, 11648514⟩

theorem bounds : slice.Valid ∧ slice.pages = 249030 := by decide +kernel

def plan : Schedule 594512257 598496736 1643104203 1654752717 :=
  .leaf slice bounds.1

end Direct300.S0142
