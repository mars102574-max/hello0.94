import Direct300.Schedule

namespace Direct300.S7650

def slice : Slice := ⟨26445609680, 26448911093, 89063387288, 89075031238, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206339 := by decide +kernel

def plan : Schedule 26445609680 26448911093 89063387288 89075031238 :=
  .leaf slice bounds.1

end Direct300.S7650
