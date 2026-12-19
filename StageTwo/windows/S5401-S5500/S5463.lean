import Direct300.Schedule

namespace Direct300.S5463

def slice : Slice := ⟨19175490317, 19178840320, 63598069938, 63609713886, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209376 := by decide +kernel

def plan : Schedule 19175490317 19178840320 63598069938 63609713886 :=
  .leaf slice bounds.1

end Direct300.S5463
