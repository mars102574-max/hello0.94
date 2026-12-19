import Direct300.Schedule

namespace Direct300.S9245

def slice : Slice := ⟨31689331310, 31692605994, 107635486591, 107647130541, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204668 := by decide +kernel

def plan : Schedule 31689331310 31692605994 107635486591 107647130541 :=
  .leaf slice bounds.1

end Direct300.S9245
