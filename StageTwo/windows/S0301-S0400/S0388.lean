import Direct300.Schedule

namespace Direct300.S0388

def slice : Slice := ⟨1546961574, 1550753116, 4510918567, 4522578832, 11660265⟩

theorem bounds : slice.Valid ∧ slice.pages = 236972 := by decide +kernel

def plan : Schedule 1546961574 1550753116 4510918567 4522578832 :=
  .leaf slice bounds.1

end Direct300.S0388
