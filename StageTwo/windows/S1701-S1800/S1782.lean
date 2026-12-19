import Direct300.Schedule

namespace Direct300.S1782

def slice : Slice := ⟨6589264714, 6592787289, 20733947775, 20745592785, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 220161 := by decide +kernel

def plan : Schedule 6589264714 6592787289 20733947775 20745592785 :=
  .leaf slice bounds.1

end Direct300.S1782
