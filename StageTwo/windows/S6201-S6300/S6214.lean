import Direct300.Schedule

namespace Direct300.S6214

def slice : Slice := ⟨21684146776, 21687478027, 72342675941, 72354319890, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208204 := by decide +kernel

def plan : Schedule 21684146776 21687478027 72342675941 72354319890 :=
  .leaf slice bounds.1

end Direct300.S6214
