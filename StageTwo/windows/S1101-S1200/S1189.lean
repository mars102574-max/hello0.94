import Direct300.Schedule

namespace Direct300.S1189

def slice : Slice := ⟨4482075802, 4485660922, 13828522386, 13840154354, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 224070 := by decide +kernel

def plan : Schedule 4482075802 4485660922 13828522386 13840154354 :=
  .leaf slice bounds.1

end Direct300.S1189
