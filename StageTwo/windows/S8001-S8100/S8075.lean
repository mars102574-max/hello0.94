import Direct300.Schedule

namespace Direct300.S8075

def slice : Slice := ⟨27847067151, 27850360889, 94012065786, 94023709735, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205859 := by decide +kernel

def plan : Schedule 27847067151 27850360889 94012065786 94023709735 :=
  .leaf slice bounds.1

end Direct300.S8075
