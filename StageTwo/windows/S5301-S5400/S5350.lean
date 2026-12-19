import Direct300.Schedule

namespace Direct300.S5350

def slice : Slice := ⟨18796766016, 18800119082, 62282303656, 62293947606, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209567 := by decide +kernel

def plan : Schedule 18796766016 18800119082 62282303656 62293947606 :=
  .leaf slice bounds.1

end Direct300.S5350
