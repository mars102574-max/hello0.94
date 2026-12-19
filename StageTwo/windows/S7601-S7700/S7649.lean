import Direct300.Schedule

namespace Direct300.S7649

def slice : Slice := ⟨26442308249, 26445609680, 89051743340, 89063387288, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206340 := by decide +kernel

def plan : Schedule 26442308249 26445609680 89051743340 89063387288 :=
  .leaf slice bounds.1

end Direct300.S7649
