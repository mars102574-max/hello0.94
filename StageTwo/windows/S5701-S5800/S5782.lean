import Direct300.Schedule

namespace Direct300.S5782

def slice : Slice := ⟨20242810138, 20246151854, 67312489800, 67324133749, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208858 := by decide +kernel

def plan : Schedule 20242810138 20246151854 67312489800 67324133749 :=
  .leaf slice bounds.1

end Direct300.S5782
