import Direct300.Schedule

namespace Direct300.S8614

def slice : Slice := ⟨29619908422, 29623193034, 100288154515, 100299798464, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205289 := by decide +kernel

def plan : Schedule 29619908422 29623193034 100288154515 100299798464 :=
  .leaf slice bounds.1

end Direct300.S8614
