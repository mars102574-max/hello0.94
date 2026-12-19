import Direct300.Schedule

namespace Direct300.S0169

def slice : Slice := ⟨701616432, 705565415, 1957614069, 1969262584, 11648515⟩

theorem bounds : slice.Valid ∧ slice.pages = 246812 := by decide +kernel

def plan : Schedule 701616432 705565415 1957614069 1969262584 :=
  .leaf slice bounds.1

end Direct300.S0169
