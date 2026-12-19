import Direct300.Schedule

namespace Direct300.S0108

def slice : Slice := ⟨458089138, 462130740, 1247054743, 1258703255, 11648512⟩

theorem bounds : slice.Valid ∧ slice.pages = 252601 := by decide +kernel

def plan : Schedule 458089138 462130740 1247054743 1258703255 :=
  .leaf slice bounds.1

end Direct300.S0108
