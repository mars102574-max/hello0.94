import Direct300.Schedule

namespace Direct300.S8022

def slice : Slice := ⟨27672473868, 27675768539, 93394936469, 93406580418, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205917 := by decide +kernel

def plan : Schedule 27672473868 27675768539 93394936469 93406580418 :=
  .leaf slice bounds.1

end Direct300.S8022
