import Direct300.Schedule

namespace Direct300.S9365

def slice : Slice := ⟨32082185748, 32085458627, 109032760520, 109044404469, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204555 := by decide +kernel

def plan : Schedule 32082185748 32085458627 109032760520 109044404469 :=
  .leaf slice bounds.1

end Direct300.S9365
