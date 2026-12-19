import Direct300.Schedule

namespace Direct300.S4106

def slice : Slice := ⟨14602202567, 14605595197, 47796949688, 47808594698, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212040 := by decide +kernel

def plan : Schedule 14602202567 14605595197 47796949688 47808594698 :=
  .leaf slice bounds.1

end Direct300.S4106
