import Direct300.Schedule

namespace Direct300.S1752

def slice : Slice := ⟨6483545050, 6487070369, 20384597495, 20396242502, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 220333 := by decide +kernel

def plan : Schedule 6483545050 6487070369 20384597495 20396242502 :=
  .leaf slice bounds.1

end Direct300.S1752
