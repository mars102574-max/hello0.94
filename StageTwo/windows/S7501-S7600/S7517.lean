import Direct300.Schedule

namespace Direct300.S7517

def slice : Slice := ⟨26006355025, 26009658935, 87514742017, 87526385968, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206495 := by decide +kernel

def plan : Schedule 26006355025 26009658935 87514742017 87526385968 :=
  .leaf slice bounds.1

end Direct300.S7517
