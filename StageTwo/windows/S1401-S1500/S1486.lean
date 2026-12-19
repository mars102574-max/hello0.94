import Direct300.Schedule

namespace Direct300.S1486

def slice : Slice := ⟨5542334159, 5545886315, 17287024984, 17298669994, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 222010 := by decide +kernel

def plan : Schedule 5542334159 5545886315 17287024984 17298669994 :=
  .leaf slice bounds.1

end Direct300.S1486
