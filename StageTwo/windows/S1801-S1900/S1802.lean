import Direct300.Schedule

namespace Direct300.S1802

def slice : Slice := ⟨6659699063, 6663219837, 20966847964, 20978492975, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 220049 := by decide +kernel

def plan : Schedule 6659699063 6663219837 20966847964 20978492975 :=
  .leaf slice bounds.1

end Direct300.S1802
