import Direct300.Schedule

namespace Direct300.S0387

def slice : Slice := ⟨1543169551, 1546961574, 4499258301, 4510918567, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 237002 := by decide +kernel

def plan : Schedule 1543169551 1546961574 4499258301 4510918567 :=
  .leaf slice bounds.1

end Direct300.S0387
