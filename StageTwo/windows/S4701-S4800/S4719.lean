import Direct300.Schedule

namespace Direct300.S4719

def slice : Slice := ⟨16675266802, 16678638371, 54934971581, 54946615529, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210724 := by decide +kernel

def plan : Schedule 16675266802 16678638371 54934971581 54946615529 :=
  .leaf slice bounds.1

end Direct300.S4719
