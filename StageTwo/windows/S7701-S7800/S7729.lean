import Direct300.Schedule

namespace Direct300.S7729

def slice : Slice := ⟨26706364195, 26709664147, 89983259291, 89994903241, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206247 := by decide +kernel

def plan : Schedule 26706364195 26709664147 89983259291 89994903241 :=
  .leaf slice bounds.1

end Direct300.S7729
