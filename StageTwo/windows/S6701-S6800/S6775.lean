import Direct300.Schedule

namespace Direct300.S6775

def slice : Slice := ⟨23549432623, 23552751405, 78874931560, 78886575509, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207424 := by decide +kernel

def plan : Schedule 23549432623 23552751405 78874931560 78886575509 :=
  .leaf slice bounds.1

end Direct300.S6775
