import Direct300.Schedule

namespace Direct300.S7448

def slice : Slice := ⟨25778339333, 25781644557, 86711309510, 86722953459, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206577 := by decide +kernel

def plan : Schedule 25778339333 25781644557 86711309510 86722953459 :=
  .leaf slice bounds.1

end Direct300.S7448
