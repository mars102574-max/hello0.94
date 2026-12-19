import Direct300.Schedule

namespace Direct300.S2650

def slice : Slice := ⟨9617599099, 9621058704, 30841815961, 30853460970, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216226 := by decide +kernel

def plan : Schedule 9617599099 9621058704 30841815961 30853460970 :=
  .leaf slice bounds.1

end Direct300.S2650
