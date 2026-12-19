import Direct300.Schedule

namespace Direct300.S0522

def slice : Slice := ⟨2050117723, 2053845794, 6069998647, 6081630618, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 233005 := by decide +kernel

def plan : Schedule 2050117723 2053845794 6069998647 6081630618 :=
  .leaf slice bounds.1

end Direct300.S0522
