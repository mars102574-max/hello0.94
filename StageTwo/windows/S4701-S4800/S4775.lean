import Direct300.Schedule

namespace Direct300.S4775

def slice : Slice := ⟨16864026526, 16867396348, 55587032746, 55598676696, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210614 := by decide +kernel

def plan : Schedule 16864026526 16867396348 55587032746 55598676696 :=
  .leaf slice bounds.1

end Direct300.S4775
