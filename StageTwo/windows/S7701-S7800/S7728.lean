import Direct300.Schedule

namespace Direct300.S7728

def slice : Slice := ⟨26703064225, 26706364195, 89971615341, 89983259291, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206249 := by decide +kernel

def plan : Schedule 26703064225 26706364195 89971615341 89983259291 :=
  .leaf slice bounds.1

end Direct300.S7728
