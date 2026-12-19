import Direct300.Schedule

namespace Direct300.S5855

def slice : Slice := ⟨20486689483, 20490029373, 68162498103, 68174142057, 11643954⟩

theorem bounds : slice.Valid ∧ slice.pages = 208744 := by decide +kernel

def plan : Schedule 20486689483 20490029373 68162498103 68174142057 :=
  .leaf slice bounds.1

end Direct300.S5855
