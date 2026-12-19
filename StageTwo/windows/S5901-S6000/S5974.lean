import Direct300.Schedule

namespace Direct300.S5974

def slice : Slice := ⟨20883963049, 20887300012, 69548128085, 69559772033, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208561 := by decide +kernel

def plan : Schedule 20883963049 20887300012 69548128085 69559772033 :=
  .leaf slice bounds.1

end Direct300.S5974
