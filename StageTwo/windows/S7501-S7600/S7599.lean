import Direct300.Schedule

namespace Direct300.S7599

def slice : Slice := ⟨26277212915, 26280515279, 88469545870, 88481189817, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206398 := by decide +kernel

def plan : Schedule 26277212915 26280515279 88469545870 88481189817 :=
  .leaf slice bounds.1

end Direct300.S7599
