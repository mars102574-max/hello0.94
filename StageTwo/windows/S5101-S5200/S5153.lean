import Direct300.Schedule

namespace Direct300.S5153

def slice : Slice := ⟨18135670146, 18139028723, 59988445622, 60000089574, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209912 := by decide +kernel

def plan : Schedule 18135670146 18139028723 59988445622 60000089574 :=
  .leaf slice bounds.1

end Direct300.S5153
