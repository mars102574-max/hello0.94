import Direct300.Schedule

namespace Direct300.S9261

def slice : Slice := ⟨31741724437, 31744998879, 107821789781, 107833433730, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204653 := by decide +kernel

def plan : Schedule 31741724437 31744998879 107821789781 107833433730 :=
  .leaf slice bounds.1

end Direct300.S9261
