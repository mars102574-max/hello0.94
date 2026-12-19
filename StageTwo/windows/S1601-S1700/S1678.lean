import Direct300.Schedule

namespace Direct300.S1678

def slice : Slice := ⟨6222411142, 6225943456, 19522866796, 19534511806, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 220770 := by decide +kernel

def plan : Schedule 6222411142 6225943456 19522866796 19534511806 :=
  .leaf slice bounds.1

end Direct300.S1678
