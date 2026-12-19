import Direct300.Schedule

namespace Direct300.S5856

def slice : Slice := ⟨20490029373, 20493369237, 68174142057, 68185786005, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208742 := by decide +kernel

def plan : Schedule 20490029373 20493369237 68174142057 68185786005 :=
  .leaf slice bounds.1

end Direct300.S5856
