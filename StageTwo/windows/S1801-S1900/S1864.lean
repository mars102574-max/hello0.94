import Direct300.Schedule

namespace Direct300.S1864

def slice : Slice := ⟨6877819751, 6881335075, 21688838548, 21700483559, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 219708 := by decide +kernel

def plan : Schedule 6877819751 6881335075 21688838548 21700483559 :=
  .leaf slice bounds.1

end Direct300.S1864
