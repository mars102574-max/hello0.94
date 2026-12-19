import Direct300.Schedule

namespace Direct300.S8076

def slice : Slice := ⟨27850360889, 27853654610, 94023709735, 94035353685, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205858 := by decide +kernel

def plan : Schedule 27850360889 27853654610 94023709735 94035353685 :=
  .leaf slice bounds.1

end Direct300.S8076
