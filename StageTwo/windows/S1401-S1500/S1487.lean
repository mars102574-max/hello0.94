import Direct300.Schedule

namespace Direct300.S1487

def slice : Slice := ⟨5545886315, 5549438361, 17298669994, 17310315005, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 222003 := by decide +kernel

def plan : Schedule 5545886315 5549438361 17298669994 17310315005 :=
  .leaf slice bounds.1

end Direct300.S1487
