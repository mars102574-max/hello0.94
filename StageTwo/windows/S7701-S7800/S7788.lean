import Direct300.Schedule

namespace Direct300.S7788

def slice : Slice := ⟨26901029963, 26904328834, 90670252306, 90681896255, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206180 := by decide +kernel

def plan : Schedule 26901029963 26904328834 90670252306 90681896255 :=
  .leaf slice bounds.1

end Direct300.S7788
