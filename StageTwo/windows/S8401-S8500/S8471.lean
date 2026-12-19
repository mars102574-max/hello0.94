import Direct300.Schedule

namespace Direct300.S8471

def slice : Slice := ⟨29150039511, 29153326483, 98623069750, 98634713702, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205436 := by decide +kernel

def plan : Schedule 29150039511 29153326483 98623069750 98634713702 :=
  .leaf slice bounds.1

end Direct300.S8471
