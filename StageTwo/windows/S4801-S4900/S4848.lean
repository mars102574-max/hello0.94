import Direct300.Schedule

namespace Direct300.S4848

def slice : Slice := ⟨17109942455, 17113310031, 56437041055, 56448685003, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210474 := by decide +kernel

def plan : Schedule 17109942455 17113310031 56437041055 56448685003 :=
  .leaf slice bounds.1

end Direct300.S4848
