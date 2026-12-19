import Direct300.Schedule

namespace Direct300.S7817

def slice : Slice := ⟨26996689829, 26999988173, 91007926838, 91019570790, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206147 := by decide +kernel

def plan : Schedule 26996689829 26999988173 91007926838 91019570790 :=
  .leaf slice bounds.1

end Direct300.S7817
