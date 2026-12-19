import Direct300.Schedule

namespace Direct300.S5193

def slice : Slice := ⟨18269991005, 18273348445, 60454203598, 60465847550, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209840 := by decide +kernel

def plan : Schedule 18269991005 18273348445 60454203598 60465847550 :=
  .leaf slice bounds.1

end Direct300.S5193
