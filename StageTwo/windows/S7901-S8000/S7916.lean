import Direct300.Schedule

namespace Direct300.S7916

def slice : Slice := ⟨27323138079, 27326434636, 92160677829, 92172321778, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206035 := by decide +kernel

def plan : Schedule 27323138079 27326434636 92160677829 92172321778 :=
  .leaf slice bounds.1

end Direct300.S7916
