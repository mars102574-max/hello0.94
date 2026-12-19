import Direct300.Schedule

namespace Direct300.S2831

def slice : Slice := ⟨10242852108, 10246301442, 32949562667, 32961207676, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215584 := by decide +kernel

def plan : Schedule 10242852108 10246301442 32949562667 32961207676 :=
  .leaf slice bounds.1

end Direct300.S2831
