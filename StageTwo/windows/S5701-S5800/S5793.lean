import Direct300.Schedule

namespace Direct300.S5793

def slice : Slice := ⟨20279567628, 20282909067, 67440573243, 67452217192, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208840 := by decide +kernel

def plan : Schedule 20279567628 20282909067 67440573243 67452217192 :=
  .leaf slice bounds.1

end Direct300.S5793
