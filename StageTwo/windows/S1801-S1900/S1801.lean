import Direct300.Schedule

namespace Direct300.S1801

def slice : Slice := ⟨6656178200, 6659699063, 20955202955, 20966847964, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220054 := by decide +kernel

def plan : Schedule 6656178200 6659699063 20955202955 20966847964 :=
  .leaf slice bounds.1

end Direct300.S1801
