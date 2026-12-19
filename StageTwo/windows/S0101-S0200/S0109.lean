import Direct300.Schedule

namespace Direct300.S0109

def slice : Slice := ⟨462130740, 466170393, 1258703255, 1270351771, 11648516⟩

theorem bounds : slice.Valid ∧ slice.pages = 252479 := by decide +kernel

def plan : Schedule 462130740 466170393 1258703255 1270351771 :=
  .leaf slice bounds.1

end Direct300.S0109
