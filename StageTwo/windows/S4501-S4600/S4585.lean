import Direct300.Schedule

namespace Direct300.S4585

def slice : Slice := ⟨16223189382, 16226565227, 53374682361, 53386326310, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210991 := by decide +kernel

def plan : Schedule 16223189382 16226565227 53374682361 53386326310 :=
  .leaf slice bounds.1

end Direct300.S4585
