import Direct300.Schedule

namespace Direct300.S4062

def slice : Slice := ⟨14452890534, 14456284781, 47284569273, 47296214281, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212141 := by decide +kernel

def plan : Schedule 14452890534 14456284781 47284569273 47296214281 :=
  .leaf slice bounds.1

end Direct300.S4062
