import Direct300.Schedule

namespace Direct300.S7593

def slice : Slice := ⟨26257398334, 26260700811, 88399682172, 88411326122, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206405 := by decide +kernel

def plan : Schedule 26257398334 26260700811 88399682172 88411326122 :=
  .leaf slice bounds.1

end Direct300.S7593
