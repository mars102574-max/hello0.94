import Direct300.Schedule

namespace Direct300.S4971

def slice : Slice := ⟨17523927533, 17527291408, 57869246831, 57880890780, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210243 := by decide +kernel

def plan : Schedule 17523927533 17527291408 57869246831 57880890780 :=
  .leaf slice bounds.1

end Direct300.S4971
