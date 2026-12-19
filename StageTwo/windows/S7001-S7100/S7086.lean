import Direct300.Schedule

namespace Direct300.S7086

def slice : Slice := ⟨24580567698, 24583880042, 82496199822, 82507843774, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207022 := by decide +kernel

def plan : Schedule 24580567698 24583880042 82496199822 82507843774 :=
  .leaf slice bounds.1

end Direct300.S7086
