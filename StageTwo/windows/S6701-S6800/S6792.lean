import Direct300.Schedule

namespace Direct300.S6792

def slice : Slice := ⟨23605849034, 23609167456, 79072878699, 79084522650, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207402 := by decide +kernel

def plan : Schedule 23605849034 23609167456 79072878699 79084522650 :=
  .leaf slice bounds.1

end Direct300.S6792
