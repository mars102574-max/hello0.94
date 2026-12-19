import Direct300.Schedule

namespace Direct300.S9244

def slice : Slice := ⟨31686056611, 31689331310, 107623842643, 107635486591, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204669 := by decide +kernel

def plan : Schedule 31686056611 31689331310 107623842643 107635486591 :=
  .leaf slice bounds.1

end Direct300.S9244
