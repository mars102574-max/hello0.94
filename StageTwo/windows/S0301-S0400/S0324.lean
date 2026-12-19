import Direct300.Schedule

namespace Direct300.S0324

def slice : Slice := ⟨1303237090, 1307062525, 3764661525, 3776321790, 11660265⟩

theorem bounds : slice.Valid ∧ slice.pages = 239090 := by decide +kernel

def plan : Schedule 1303237090 1307062525 3764661525 3776321790 :=
  .leaf slice bounds.1

end Direct300.S0324
