import Direct300.Schedule

namespace Direct300.S0743

def slice : Slice := ⟨2866687486, 2870352923, 8640663934, 8652295905, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 229090 := by decide +kernel

def plan : Schedule 2866687486 2870352923 8640663934 8652295905 :=
  .leaf slice bounds.1

end Direct300.S0743
