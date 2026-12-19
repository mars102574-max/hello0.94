import Direct300.Schedule

namespace Direct300.S6213

def slice : Slice := ⟨21680815502, 21684146776, 72331031992, 72342675941, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208205 := by decide +kernel

def plan : Schedule 21680815502 21684146776 72331031992 72342675941 :=
  .leaf slice bounds.1

end Direct300.S6213
