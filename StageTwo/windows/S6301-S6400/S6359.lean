import Direct300.Schedule

namespace Direct300.S6359

def slice : Slice := ⟨22166936940, 22170264854, 74031048607, 74042692554, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207995 := by decide +kernel

def plan : Schedule 22166936940 22170264854 74031048607 74042692554 :=
  .leaf slice bounds.1

end Direct300.S6359
