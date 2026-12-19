import Direct300.Schedule

namespace Direct300.S9264

def slice : Slice := ⟨31751547717, 31754822114, 107856721628, 107868365579, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204650 := by decide +kernel

def plan : Schedule 31751547717 31754822114 107856721628 107868365579 :=
  .leaf slice bounds.1

end Direct300.S9264
