import Direct300.Schedule

namespace Direct300.S7125

def slice : Slice := ⟨24709734142, 24713045700, 82950313851, 82961957801, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206973 := by decide +kernel

def plan : Schedule 24709734142 24713045700 82950313851 82961957801 :=
  .leaf slice bounds.1

end Direct300.S7125
