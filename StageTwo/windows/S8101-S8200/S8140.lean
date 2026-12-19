import Direct300.Schedule

namespace Direct300.S8140

def slice : Slice := ⟨28061123762, 28064416365, 94768922498, 94780566447, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205788 := by decide +kernel

def plan : Schedule 28061123762 28064416365 94768922498 94780566447 :=
  .leaf slice bounds.1

end Direct300.S8140
