import Direct300.Schedule

namespace Direct300.S8789

def slice : Slice := ⟨30194468388, 30197750170, 102325845660, 102337489612, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205112 := by decide +kernel

def plan : Schedule 30194468388 30197750170 102325845660 102337489612 :=
  .leaf slice bounds.1

end Direct300.S8789
