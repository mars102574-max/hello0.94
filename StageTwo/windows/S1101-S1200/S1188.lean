import Direct300.Schedule

namespace Direct300.S1188

def slice : Slice := ⟨4478490540, 4482075802, 13816890414, 13828522386, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 224079 := by decide +kernel

def plan : Schedule 4478490540 4482075802 13816890414 13828522386 :=
  .leaf slice bounds.1

end Direct300.S1188
