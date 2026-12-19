import Direct300.Schedule

namespace Direct300.S5830

def slice : Slice := ⟨20403184165, 20406524677, 67871399371, 67883043320, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208782 := by decide +kernel

def plan : Schedule 20403184165 20406524677 67871399371 67883043320 :=
  .leaf slice bounds.1

end Direct300.S5830
