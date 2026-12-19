import Direct300.Schedule

namespace Direct300.S8472

def slice : Slice := ⟨29153326483, 29156613438, 98634713702, 98646357650, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205435 := by decide +kernel

def plan : Schedule 29153326483 29156613438 98634713702 98646357650 :=
  .leaf slice bounds.1

end Direct300.S8472
