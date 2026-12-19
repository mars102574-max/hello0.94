import Direct300.Schedule

namespace Direct300.S6322

def slice : Slice := ⟨22043788092, 22047116850, 73600222477, 73611866427, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208048 := by decide +kernel

def plan : Schedule 22043788092 22047116850 73600222477 73611866427 :=
  .leaf slice bounds.1

end Direct300.S6322
