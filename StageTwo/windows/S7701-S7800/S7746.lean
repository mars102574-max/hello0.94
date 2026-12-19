import Direct300.Schedule

namespace Direct300.S7746

def slice : Slice := ⟨26762460874, 26765760514, 90181206429, 90192850382, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 206228 := by decide +kernel

def plan : Schedule 26762460874 26765760514 90181206429 90192850382 :=
  .leaf slice bounds.1

end Direct300.S7746
